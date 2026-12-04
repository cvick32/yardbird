//! Atomic VMT progress checkpoints used by Garden.
use super::RunProgress;
use crate::profiling::{Phase, ProgressTiming};
use anyhow::Context;
use std::{
    cell::RefCell,
    io::Write,
    path::{Path, PathBuf},
    rc::Rc,
    time::{Duration, Instant},
};

pub(crate) type SharedProgress = Rc<RefCell<ProgressCheckpoint>>;

#[derive(Debug)]
pub(crate) struct ProgressCheckpoint {
    start: Instant,
    phase: Phase,
    totals: ProgressTiming,
    path: Option<PathBuf>,
    deadline: Option<Duration>,
    timeout_timing: Option<ProgressTiming>,
    last_progress: Option<RunProgress>,
    last_write: Option<Instant>,
    write_error: Option<anyhow::Error>,
}

impl ProgressCheckpoint {
    pub(super) fn new(start: Instant, deadline: Option<Instant>, path: Option<PathBuf>) -> Self {
        let deadline = deadline.map(|end| end.saturating_duration_since(start));
        Self {
            start,
            phase: Phase::Other,
            totals: ProgressTiming::default(),
            path,
            deadline,
            timeout_timing: deadline.map(|end| ProgressTiming {
                elapsed_secs: end.as_secs_f64(),
                ..Default::default()
            }),
            last_progress: None,
            last_write: None,
            write_error: None,
        }
    }

    pub(super) fn snapshot(&self) -> ProgressTiming {
        self.totals.through(self.phase, self.start.elapsed())
    }

    // The profiler calls this at both ends of each timed operation, including
    // solver calls nested inside refinement. Keep the last pre-deadline event.
    pub(crate) fn switch(&mut self, phase: Phase, at: Instant) -> (Phase, Instant) {
        let elapsed = at - self.start;
        self.totals = self.totals.through(self.phase, elapsed);
        let previous = std::mem::replace(&mut self.phase, phase);
        if let Some(deadline) = self.deadline.filter(|end| elapsed < *end) {
            self.timeout_timing = Some(self.totals.through(phase, deadline));
            if let (Some(path), Some(snapshot)) = (&self.path, &mut self.last_progress) {
                snapshot.set_timing(self.totals);
                snapshot.timing_at_timeout = self.timeout_timing;
                if let Err(err) = save(path, snapshot) {
                    self.write_error = Some(err);
                }
            }
        }
        // Use this same start in the profiler so the write is outside the operation.
        let start = Instant::now();
        self.totals.elapsed_secs = (start - self.start).as_secs_f64();
        (previous, start)
    }

    pub(super) fn write(
        &mut self,
        progress: &mut RunProgress,
        running: bool,
        force: bool,
    ) -> anyhow::Result<()> {
        if let Some(err) = self.write_error.take() {
            return Err(err);
        }
        progress.set_timing(self.snapshot());
        progress.timing_at_timeout = self
            .timeout_timing
            .filter(|limit| running || progress.elapsed_wall_secs >= limit.elapsed_secs);
        let Some(path) = &self.path else {
            return Ok(());
        };
        if !force
            && self
                .last_write
                .is_some_and(|t| t.elapsed() < Duration::from_millis(250))
        {
            return Ok(());
        }
        let mut snapshot = progress.clone();
        if running {
            snapshot.termination_reason = "running".into();
        }
        save(path, &snapshot)?;
        if self.deadline.is_some() {
            self.last_progress = Some(snapshot);
        }
        self.last_write = Some(Instant::now());
        Ok(())
    }
}

fn save(path: &Path, progress: &RunProgress) -> anyhow::Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut temp = tempfile::NamedTempFile::new_in(parent)?;
    temp.write_all(&serde_json::to_vec(progress)?)?;
    temp.persist(path)
        .with_context(|| format!("saving progress checkpoint {}", path.display()))?;
    Ok(())
}
