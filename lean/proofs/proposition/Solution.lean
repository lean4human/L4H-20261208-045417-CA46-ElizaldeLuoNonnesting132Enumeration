import Target
import Nonnesting132.Series

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [Nonnesting132.original_series_eq]
  exact Nonnesting132.countingSeries_cubic
