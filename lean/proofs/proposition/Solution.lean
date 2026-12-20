import Target
import LFCount
import LFInduction

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact LinFu.bridge n (LinFu.counts LinFu.word_equality n hn)
