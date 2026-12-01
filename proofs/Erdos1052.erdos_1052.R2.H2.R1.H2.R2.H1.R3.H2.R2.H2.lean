import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2
import Mathlib

set_option maxHeartbeats 400000 in

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H2.R2`.

The unitary divisors of `n > 0` are exactly the products `∏ p ∈ s, p ^ n.factorization p` over
subsets `s` of `n.primeFactors`: coprimality with the cofactor forces every prime dividing `d`
to carry its full exponent in `n`. Summing over all subsets distributes into
`∏ p, (1 + p ^ n.factorization p)` by `Finset.prod_one_add`. A unitary perfect number satisfies
`∑ proper = n`; the full unitary set is the proper set plus `n` itself, hence the product equals
`2 * n = n + n`. -/

-- Credit: @TnzGit

private theorem single_sum (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    s.sum (fun q => Finsupp.single q (n.factorization q))
      = s.sum (fun q => (q ^ n.factorization q).factorization) := by
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (hs hq))]

private theorem hfac_pow_dvd (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ) (hsub : s ⊆ n.primeFactors)
    (hS : ∀ q ∈ s, q ^ n.factorization q ≠ 0) :
    (∏ p ∈ s, p ^ n.factorization p) ∣ n := by
  have heq : (∏ p ∈ s, p ^ n.factorization p).factorization
      = s.sum (fun q => Finsupp.single q (n.factorization q)) :=
    (Nat.factorization_prod hS).trans (single_sum n s hsub).symm
  refine (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hS) hn).mp ?_
  rw [heq]
  refine Finsupp.le_def.mpr fun p => ?_
  by_cases hp : p ∈ s
  · have h : (s.sum (fun q => Finsupp.single q (n.factorization q))) p = n.factorization p := by
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply, hp]
    exact h.le
  · have h : (s.sum (fun q => Finsupp.single q (n.factorization q))) p = 0 := by
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply, hp]
    rw [h]
    exact Nat.zero_le _

private theorem hpowerset_inj (n : ℕ) (hn : n ≠ 0) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p ^ n.factorization p)
      (↑(n.primeFactors.powerset)) := by
  classical
  intro a ha b hb hab
  apply Finset.ext
  intro p
  have ha' : a ⊆ n.primeFactors := Finset.mem_powerset.mp ha
  have hb' : b ⊆ n.primeFactors := Finset.mem_powerset.mp hb
  have hS : ∀ q ∈ a, q ^ n.factorization q ≠ 0 := fun q hq =>
    Nat.ne_of_gt (Nat.one_le_pow _ _
      (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (ha' hq))))
  have hT : ∀ q ∈ b, q ^ n.factorization q ≠ 0 := fun q hq =>
    Nat.ne_of_gt (Nat.one_le_pow _ _
      (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (hb' hq))))
  have h1 := congrArg Nat.factorization hab
  rw [Nat.factorization_prod hS, Nat.factorization_prod hT,
    ← single_sum n a ha', ← single_sum n b hb'] at h1
  have h2 := congrFun (congrArg DFunLike.coe h1) p
  rw [Finset.sum_apply', Finset.sum_apply'] at h2
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · by_contra h
    have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors (ha' hp)) hn
      ((Nat.mem_primeFactors.mp (ha' hp)).2).1
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', if_pos hp, if_neg h] at h2
    omega
  · by_contra h
    have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors (hb' hp)) hn
      ((Nat.mem_primeFactors.mp (hb' hp)).2).1
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', if_pos hp, if_neg h] at h2
    omega

private theorem fullUnitary (hn : n ≠ 0) :
    {d ∈ Finset.Ico 1 (n + 1) | d ∣ n ∧ d.Coprime (n / d)}
      = n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p ^ n.factorization p) := by
  classical
  apply Finset.ext
  intro d
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hIco, hconj⟩
    have hd1 := hIco.1
    have hlt := hIco.2
    have hdvd := hconj.1
    have hcp := hconj.2
    set s := n.primeFactors.filter (fun p => p ∣ d) with hs'
    have hd0 : d ≠ 0 := Nat.ne_of_gt hd1
    have hdm := Nat.div_mul_cancel hdvd
    have hnd0 : n / d ≠ 0 := by
      intro hh
      rw [hh, Nat.zero_mul] at hdm
      omega
    have hmul : n = d * (n / d) :=
      ((Nat.div_mul_cancel hdvd).symm).trans (Nat.mul_comm (n / d) d)
    have hS : ∀ q ∈ s, q ^ n.factorization q ≠ 0 := fun q hq =>
      Nat.ne_of_gt (Nat.one_le_pow _ _ (Nat.Prime.pos
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)))
    have hprod0 : ∏ p ∈ s, p ^ n.factorization p ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
    have hfac : d.factorization = s.sum (fun q => Finsupp.single q (n.factorization q)) := by
      refine Finsupp.ext fun q => ?_
      have hq := congrFun (congrArg DFunLike.coe (congrArg Nat.factorization hmul)) q
      rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply] at hq
      by_cases hqs : q ∈ s
      · obtain ⟨hqpf, hqd⟩ := Finset.mem_filter.mp hqs
        have hprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have hcop : ¬ q ∣ n / d := fun h =>
          absurd hcp (Nat.not_coprime_of_dvd_of_dvd (Nat.Prime.one_lt hprime) hqd h)
        have hz : (n / d).factorization q = 0 :=
          (Nat.factorization_eq_zero_iff (n / d) q).2 (Or.inr (Or.inl hcop))
        rw [hz, add_zero] at hq
        have hR : (s.sum (fun a => Finsupp.single a (n.factorization a))) q
            = n.factorization q := by
          rw [Finset.sum_apply']
          simp [Finsupp.single_apply, hqs]
        exact hq.symm.trans hR.symm
      · have hz : d.factorization q = 0 := by
          by_cases hqp : q.Prime
          · have hqd : ¬ q ∣ d := fun h =>
              absurd (Finset.mem_filter.mpr
                ⟨(Nat.mem_primeFactors.mpr ⟨hqp, Nat.dvd_trans h hdvd, hn⟩), h⟩) hqs
            exact (Nat.factorization_eq_zero_iff d q).2 (Or.inr (Or.inl hqd))
          · exact Nat.factorization_eq_zero_of_not_prime d hqp
        have hL : (s.sum (fun a => Finsupp.single a (n.factorization a))) q = 0 := by
          rw [Finset.sum_apply']
          simp [Finsupp.single_apply, hqs]
        exact hz.trans hL.symm
    refine ⟨s, ?_, ?_⟩
    · exact Finset.filter_subset (fun p => p ∣ d) n.primeFactors
    · refine Nat.factorization_inj hprod0 hd0 ?_
      rw [Nat.factorization_prod hS, ← single_sum n s
        (Finset.filter_subset (fun p => p ∣ d) n.primeFactors), hfac]

  · rintro ⟨s, hsub, rfl⟩
    have hS : ∀ q ∈ s, q ^ n.factorization q ≠ 0 := fun q hq =>
      Nat.ne_of_gt (Nat.one_le_pow _ _
        (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (hsub hq))))
    have hd0 : ∏ p ∈ s, p ^ n.factorization p ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
    have hdvd : (∏ p ∈ s, p ^ n.factorization p) ∣ n := hfac_pow_dvd n hn s hsub hS
    have hle : ∏ p ∈ s, p ^ n.factorization p ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, Nat.lt_succ_of_le hle⟩, hdvd, ?_⟩
    refine Nat.Coprime.prod_left (t := s) ?_
    intro p hp
    refine Nat.Coprime.pow_left (n := n.factorization p)
      ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors (hsub hp))).mpr ?_)
    intro hpd
    have hdm := Nat.div_mul_cancel hdvd
    have hnd0 : n / ∏ p ∈ s, p ^ n.factorization p ≠ 0 := by
      intro hh
      rw [hh, Nat.zero_mul] at hdm
      omega
    have hfacsum : (∏ q ∈ s, q ^ n.factorization q).factorization
        = s.sum (fun q => Finsupp.single q (n.factorization q)) := by
      rw [Nat.factorization_prod hS, ← single_sum n s hsub]
    have h := congrFun (congrArg DFunLike.coe (Nat.factorization_div hdvd)) p
    have hR : (s.sum (fun q => Finsupp.single q (n.factorization q))) p
        = n.factorization p := by
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply, hp]
    rw [Finsupp.tsub_apply, hfacsum, hR] at h
    have hpos : 0 < (n / ∏ p ∈ s, p ^ n.factorization p).factorization p :=
      Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors (hsub hp)) hnd0 hpd
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2.H2 := by
  classical
  intro n hn
  obtain ⟨hsumn, hnpos⟩ := hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  set f := fun s : Finset ℕ => ∏ p ∈ s, p ^ n.factorization p with hf
  have hfull : {d ∈ Finset.Ico 1 (n + 1) | d ∣ n ∧ d.Coprime (n / d)}
      = n.primeFactors.powerset.image f := fullUnitary hn0
  have hmem : n ∈ n.primeFactors.powerset.image f :=
    Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr (Finset.Subset.refl _),
      (Nat.prod_primeFactors_pow_factorization hn0).symm⟩
  have hpe : Erdos1052.properUnitaryDivisors n
      = {d ∈ Finset.Ico 1 (n + 1) | d ∣ n ∧ d.Coprime (n / d)}.erase n := by
    apply Finset.ext
    intro d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_erase]
    constructor
    · intro h
      refine ⟨Nat.ne_of_lt h.1.2, ⟨⟨h.1.1, Nat.lt_succ_of_lt h.1.2⟩, h.2⟩⟩
    · intro h
      refine ⟨⟨h.2.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.2.1.2) h.1⟩, h.2.2⟩
  have hered : (n.primeFactors.powerset.image f).erase n
      = Erdos1052.properUnitaryDivisors n :=
    ((congrArg (fun s : Finset ℕ => s.erase n) hfull).symm).trans hpe.symm
  have hdisj : Disjoint (Erdos1052.properUnitaryDivisors n) ({n} : Finset ℕ) := by
    rw [hpe]
    exact (Finset.disjoint_singleton_right (a := n)).mpr fun h =>
      absurd rfl (Finset.mem_erase.mp h).1
  have hun : Erdos1052.properUnitaryDivisors n ∪ {n} = n.primeFactors.powerset.image f := by
    apply Finset.ext
    intro d
    rw [← hered]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · intro h
      rcases h with (h | rfl)
      · exact h.2
      · exact hmem
    · intro h
      by_cases hd : d = n
      · exact Or.inr hd
      · exact Or.inl ⟨hd, h⟩
  have hsum_chain : ∑ x ∈ n.primeFactors.powerset.image f, x
      = ∑ x ∈ Erdos1052.properUnitaryDivisors n, x + n := by
    rw [← hun, Finset.sum_union hdisj, Finset.sum_singleton]
  have hsum_image : ∑ x ∈ n.primeFactors.powerset.image f, x
      = ∑ t ∈ n.primeFactors.powerset, f t :=
    Finset.sum_image (hpowerset_inj n hn0)
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
      = ∑ t ∈ n.primeFactors.powerset, f t :=
    Finset.prod_one_add n.primeFactors
  have hfinal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    calc ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
        = ∑ t ∈ n.primeFactors.powerset, f t := hprod
      _ = ∑ x ∈ n.primeFactors.powerset.image f, x := hsum_image.symm
      _ = ∑ x ∈ Erdos1052.properUnitaryDivisors n, x + n := hsum_chain
      _ = n + n := congrArg (fun s => s + n) hsumn
      _ = 2 * n := (Nat.two_mul n).symm
  exact ⟨hnpos, hfinal⟩
