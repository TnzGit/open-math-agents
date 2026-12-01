import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R3.H4.R1.H2.R2`

For a prime `p` the `p`-adic valuation of `m` is exactly the multiplicity of `p`
in the factorization of `m`: `padicValNat p m = m.factorization p`. This is the
symmetry of `Nat.factorization_def`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2.H1 := by
  intro p m hp
  exact (Nat.factorization_def m hp).symm
