import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R3.H3.R1.H2.R3`

A digit of `n / p ^ (j - 1)` exceeding `p / 2` makes `p ^ j ≤ 2 * n`, hence `j ≤ 2 * n`
(since `j < p ^ j`); and the digit condition implies `p ^ j ≤ 2 * (n % p ^ j)` because
`n % p ^ j = ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1)` (base-`p` digit
decomposition). So the digit-filtered `Icc 1 (Nat.log p (2 * n))` embeds into the
carry-filtered `Ico 1 (2 * n + 1)`, and `Finset.card_le_card` gives the claim.
-/

-- Credit: @TnzGit

namespace Erdos396R3H2R1H2R2H3R1H2R3H3R1H2R3H1

private lemma pow_le_two_mul_of_high_digit {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hd : p ≤ 2 * ((n / p ^ (j - 1)) % p)) : p ^ j ≤ 2 * n := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have hpow : p ^ j = p * p ^ (j - 1) := by
    conv_lhs => rw [hj_eq, pow_succ']
  have hdle : (n / p ^ (j - 1)) % p ≤ n / p ^ (j - 1) := Nat.mod_le _ _
  have hmul1 : ((n / p ^ (j - 1)) % p) * p ^ (j - 1) ≤ n := by
    calc ((n / p ^ (j - 1)) % p) * p ^ (j - 1)
        ≤ (n / p ^ (j - 1)) * p ^ (j - 1) := Nat.mul_le_mul_right _ hdle
      _ ≤ n := Nat.div_mul_le_self n _
  rw [hpow]
  calc p * p ^ (j - 1) ≤ (2 * ((n / p ^ (j - 1)) % p)) * p ^ (j - 1) := Nat.mul_le_mul_right _ hd
    _ = 2 * (((n / p ^ (j - 1)) % p) * p ^ (j - 1)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hmul1

private lemma hpj {p j : ℕ} (hj : 1 ≤ j) : p ^ j = p ^ (j - 1) * p := by
  have : j = (j - 1) + 1 := by omega
  rw [this]
  exact Nat.pow_succ p (j - 1)

private lemma mod_pow_eq {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    n % p ^ j = ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1) := by
  have hB : 0 < p ^ (j - 1) := pow_pos hp.pos (j - 1)
  have hC : n % p ^ (j - 1) < p ^ (j - 1) := Nat.mod_lt n hB
  have hA : (n / p ^ (j - 1)) % p < p := Nat.mod_lt _ hp.pos
  have hle1 : (n / p ^ (j - 1)) % p + 1 ≤ p := Nat.succ_le_of_lt hA
  have hlt : ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1) < p ^ (j - 1) * p :=
    (((Nat.add_lt_add_left hC _).trans_eq
        (by rw [Nat.add_mul, Nat.one_mul] : ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + p ^ (j - 1)
          = (((n / p ^ (j - 1)) % p) + 1) * p ^ (j - 1))).trans_le
      (Nat.mul_le_mul_right _ hle1)).trans_eq (Nat.mul_comm p (p ^ (j - 1)))
  have hn : p ^ (j - 1) * (n / p ^ (j - 1)) + n % p ^ (j - 1) = n := Nat.div_add_mod n _
  have hq : p * (n / p ^ (j - 1) / p) + (n / p ^ (j - 1)) % p = n / p ^ (j - 1) :=
    Nat.div_add_mod _ p
  have hsum : (n / p ^ (j - 1) / p) * (p ^ (j - 1) * p)
      + (((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1)) = n :=
    calc (n / p ^ (j - 1) / p) * (p ^ (j - 1) * p)
          + ((n / p ^ (j - 1)) % p * p ^ (j - 1) + n % p ^ (j - 1))
        = p ^ (j - 1) * (p * (n / p ^ (j - 1) / p) + (n / p ^ (j - 1)) % p) + n % p ^ (j - 1) := by ring
      _ = p ^ (j - 1) * (n / p ^ (j - 1)) + n % p ^ (j - 1) := by rw [hq]
      _ = n := hn
  have hlt' : ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1) < p ^ j :=
    hlt.trans_eq (hpj hj).symm
  have hd : n / p ^ j = n / p ^ (j - 1) / p := by
    rw [hpj hj]
    exact (Nat.div_div_eq_div_mul n (p ^ (j - 1)) p).symm
  have hsum2 : (((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1)) + p ^ j * (n / p ^ j) = n :=
    calc (((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1)) + p ^ j * (n / p ^ j)
        = ((n / p ^ (j - 1)) % p * p ^ (j - 1) + n % p ^ (j - 1)) + p ^ j * (n / p ^ (j - 1) / p) :=
          by rw [hd]
      _ = ((n / p ^ (j - 1)) % p * p ^ (j - 1) + n % p ^ (j - 1)) + (n / p ^ (j - 1) / p) * p ^ j :=
          by rw [Nat.mul_comm (p ^ j) _]
      _ = (n / p ^ (j - 1) / p) * p ^ j + ((n / p ^ (j - 1)) % p * p ^ (j - 1) + n % p ^ (j - 1)) :=
          Nat.add_comm _ _
      _ = (n / p ^ (j - 1) / p) * (p ^ (j - 1) * p) + ((n / p ^ (j - 1)) % p * p ^ (j - 1) + n % p ^ (j - 1)) :=
          by rw [hpj hj]
      _ = n := hsum
  exact (Nat.div_mod_unique (pow_pos hp.pos j)).2 ⟨hsum2, hlt'⟩ |>.right

end Erdos396R3H2R1H2R2H3R1H2R3H3R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p n hp
  refine Finset.card_le_card (fun j hj => ?_)
  obtain ⟨hjI, hdig⟩ := Finset.mem_filter.mp hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjI).1
  have hpow := Erdos396R3H2R1H2R2H3R1H2R3H3R1H2R3H1.pow_le_two_mul_of_high_digit hp hj1 hdig
  have hj2 : j ≤ 2 * n := Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) hpow
  have hmod : n % p ^ j = ((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1) :=
    Erdos396R3H2R1H2R2H3R1H2R3H3R1H2R3H1.mod_pow_eq hp hj1
  have hle : p ^ j ≤ 2 * (n % p ^ j) := by
    rw [hmod]
    have hpj' : p ^ j = p * p ^ (j - 1) :=
      calc p ^ j = p ^ (j - 1) * p := Erdos396R3H2R1H2R2H3R1H2R3H3R1H2R3H1.hpj hj1
        _ = p * p ^ (j - 1) := Nat.mul_comm _ _
    rw [hpj']
    calc p * p ^ (j - 1) ≤ (2 * ((n / p ^ (j - 1)) % p)) * p ^ (j - 1) :=
        Nat.mul_le_mul_right _ hdig
      _ = 2 * (((n / p ^ (j - 1)) % p) * p ^ (j - 1)) := by ring
      _ ≤ 2 * (((n / p ^ (j - 1)) % p) * p ^ (j - 1) + n % p ^ (j - 1)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, Nat.lt_succ_of_le hj2⟩, hle⟩
