-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Poset.MitrovicConjectureFiveThreeRefutation

/-- Stefan Mitrović, *Linear function of a poset*, arXiv:2504.20975v1, Conjecture 5.3.
The disproof uses Trureturing's six-element counterexample. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro target
  have upstream : D5.S3.Combinatorics.Poset.MitrovicConjectureFiveThreeRefutation.claim := target
  exact D5.S3.Combinatorics.Poset.MitrovicConjectureFiveThreeRefutation.result upstream
