module

public import Mathlib

@[expose] public section

open MeasureTheory

namespace KoldobskyDiscreteSlicing

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ)

/-- The central hyperplane $y^\perp = \{x \in \mathbb{R}^n : \langle x, y \rangle = 0\}$
orthogonal to $y$. -/
def centralHyperplane {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x y = 0}

section Proof

/-- The $\ell_1$-ball of radius `r` in `Fin n → ℝ`. -/
private def crossPolytopePi (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, |x i| ≤ r}

/-- The unit cross-polytope $B_1^n \subset \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
private def crossPolytope (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, |x i| ≤ 1}

private lemma crossPolytopePi_isClosed (n : ℕ) (r : ℝ) : IsClosed (crossPolytopePi n r) := by
  have hcont : Continuous fun x : Fin n → ℝ => ∑ i : Fin n, |x i| := by fun_prop
  exact isClosed_Iic.preimage hcont

private lemma crossPolytopePi_measurableSet (n : ℕ) (r : ℝ) :
    MeasurableSet (crossPolytopePi n r) :=
  (crossPolytopePi_isClosed n r).measurableSet

private lemma crossPolytope_convex (n : ℕ) : Convex ℝ (crossPolytope n) := by
  intro x hx y hy a b ha hb hab
  show ∑ i : Fin n, |(a • x + b • y) i| ≤ 1
  calc ∑ i : Fin n, |(a • x + b • y) i|
      = ∑ i : Fin n, |a * x i + b * y i| := by rfl
    _ ≤ ∑ i : Fin n, (|a * x i| + |b * y i|) :=
        Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = ∑ i : Fin n, (a * |x i| + b * |y i|) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by
        have h1 : a * (∑ i : Fin n, |x i|) ≤ a * 1 := mul_le_mul_of_nonneg_left hx ha
        have h2 : b * (∑ i : Fin n, |y i|) ≤ b * 1 := mul_le_mul_of_nonneg_left hy hb
        linarith
    _ = 1 := by linarith

private lemma crossPolytope_symm (n : ℕ) : ∀ x ∈ crossPolytope n, -x ∈ crossPolytope n := by
  intro x hx
  show ∑ i : Fin n, |(-x) i| ≤ 1
  simpa [crossPolytope] using hx

private lemma crossPolytope_isCompact (n : ℕ) : IsCompact (crossPolytope n) := by
  have hclosed : IsClosed (crossPolytope n) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, |x i| := by fun_prop
    exact isClosed_Iic.preimage hcont
  have hsub : crossPolytope n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          = ∑ i : Fin n, |x i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, |x i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle1 : |x i| ≤ 1 := by
              calc |x i| ≤ ∑ j : Fin n, |x j| :=
                    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
                      (Finset.mem_univ i)
                _ ≤ 1 := hx
            nlinarith [abs_nonneg (x i)]
        _ ≤ 1 := hx
        _ = 1 ^ 2 := by norm_num
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset hclosed hsub

private lemma crossPolytope_span_top (n : ℕ) :
    Submodule.span ℝ (crossPolytope n ∩ intLattice n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hbasis : ∀ i : Fin n,
      EuclideanSpace.single i (1 : ℝ) ∈ crossPolytope n ∩ intLattice n := by
    intro i
    refine ⟨?_, ?_⟩
    · show ∑ j : Fin n, |(EuclideanSpace.single i (1 : ℝ)) j| ≤ 1
      simp [EuclideanSpace.single, apply_ite]
    · refine ⟨Pi.single i (1 : ℤ), ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hji]
  have hx_eq : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (hbasis i))

private lemma crossPolytope_inter_intLattice_finite (n : ℕ) :
    (crossPolytope n ∩ intLattice n).Finite := by
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)
  have hsub : crossPolytope n ∩ intLattice n ⊆
      (S.image fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ) : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨hxK, z, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨z, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hle1 : |(z i : ℝ)| ≤ 1 := by
      calc |(z i : ℝ)|
          ≤ ∑ j : Fin n, |(z j : ℝ)| :=
            Finset.single_le_sum (f := fun j => |(z j : ℝ)|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
        _ ≤ 1 := hxK
    have habs : |z i| ≤ 1 := by exact_mod_cast hle1
    have hlo : -1 ≤ z i := by linarith [neg_abs_le (z i)]
    have hhi : z i ≤ 1 := by linarith [le_abs_self (z i)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.finite_toSet _).subset hsub

/-- Upper bound on the Lebesgue measure of the $\ell_1$-ball $B_1^n(r)$ in $\mathbb{R}^n$:
$\operatorname{vol}_n(B_1^n(r)) \le \frac{(2r)^n}{n!}$. -/
private lemma volume_crossPolytopePi_le :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r →
      volume (crossPolytopePi n r) ≤ ENNReal.ofReal ((2 * r) ^ n / (n.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [h1, Measure.pi_pi]; simp
    simp [crossPolytopePi, hr, hv]
  | succ n ih =>
    intro r hr
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S : Set (ℝ × (Fin n → ℝ)) := {p | |p.1| + ∑ i : Fin n, |p.2 i| ≤ r}
    have hpre : crossPolytopePi (n + 1) r = e ⁻¹' S := by
      ext x
      simp only [crossPolytopePi, S, Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_succ]
      rfl
    have hSmeas : MeasurableSet S := by
      have hcont : Continuous fun p : ℝ × (Fin n → ℝ) => |p.1| + ∑ i : Fin n, |p.2 i| := by fun_prop
      exact isClosed_Iic.preimage hcont |>.measurableSet
    rw [hpre, hmp.measure_preimage hSmeas.nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply hSmeas]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' S) ≤
          (Set.Icc (-r) r).indicator
            (fun t => ENNReal.ofReal ((2 * (r - |t|)) ^ n / (n.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem ht]
        have habs : |t| ≤ r := abs_le.mpr ht
        have heq : Prod.mk t ⁻¹' S = crossPolytopePi n (r - |t|) := by
          ext y
          simp only [Set.mem_preimage, S, crossPolytopePi, Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        rw [heq]
        exact ih (r - |t|) (by linarith)
      · rw [Set.indicator_of_notMem ht]
        have hgt : r < |t| := by
          rw [Set.mem_Icc] at ht
          by_contra hle
          push Not at hle
          exact ht (abs_le.mp hle)
        have hempty : Prod.mk t ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have hsum : 0 ≤ ∑ i : Fin n, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        rw [hempty, measure_empty]
    calc ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S)
        ≤ ∫⁻ t : ℝ, (Set.Icc (-r) r).indicator
            (fun t => ENNReal.ofReal ((2 * (r - |t|)) ^ n / (n.factorial : ℝ))) t :=
          lintegral_mono hslice
      _ = ∫⁻ t in Set.Icc (-r) r,
            ENNReal.ofReal ((2 * (r - |t|)) ^ n / (n.factorial : ℝ)) :=
          lintegral_indicator measurableSet_Icc _
      _ = ENNReal.ofReal (∫ t in Set.Icc (-r) r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ)) := by
          have hcont : Continuous fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ) :=
            ((continuous_const.mul (continuous_const.sub continuous_abs)).pow n).div_const _
          have hint : IntegrableOn (fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ))
              (Set.Icc (-r) r) volume :=
            hcont.continuousOn.integrableOn_Icc
          have hnn : ∀ t ∈ Set.Icc (-r) r, 0 ≤ (2 * (r - |t|)) ^ n / (n.factorial : ℝ) := by
            intro t ht
            have habs : |t| ≤ r := abs_le.mpr ht
            positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
      _ = ENNReal.ofReal ((2 * r) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          congr 1
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
          have hcont : Continuous fun t : ℝ => (2 * (r - |t|)) ^ n / (n.factorial : ℝ) :=
            ((continuous_const.mul (continuous_const.sub continuous_abs)).pow n).div_const _
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (b := (0 : ℝ))
            (hcont.intervalIntegrable (-r) 0)
            (hcont.intervalIntegrable 0 r)]
          have hright : ∫ t in (0 : ℝ)..r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
              2 ^ n / (n.factorial : ℝ) * (r ^ (n + 1) / (n + 1 : ℝ)) := by
            have hcongr : ∫ t in (0 : ℝ)..r, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
                ∫ t in (0 : ℝ)..r, (2 ^ n / (n.factorial : ℝ)) * (r - t) ^ n := by
              refine intervalIntegral.integral_congr fun t ht => ?_
              rw [Set.uIcc_of_le hr] at ht
              rw [abs_of_nonneg ht.1, mul_pow]
              ring
            rw [hcongr, intervalIntegral.integral_const_mul]
            rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ n) r (a := 0) (b := r)]
            simp [integral_pow]
          have hleft : ∫ t in (-r : ℝ)..0, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
              2 ^ n / (n.factorial : ℝ) * (r ^ (n + 1) / (n + 1 : ℝ)) := by
            have hcongr : ∫ t in (-r : ℝ)..0, (2 * (r - |t|)) ^ n / (n.factorial : ℝ) =
                ∫ t in (-r : ℝ)..0, (2 ^ n / (n.factorial : ℝ)) * (t + r) ^ n := by
              refine intervalIntegral.integral_congr fun t ht => ?_
              rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at ht
              rw [abs_of_nonpos ht.2, mul_pow]
              ring
            rw [hcongr, intervalIntegral.integral_const_mul]
            rw [intervalIntegral.integral_comp_add_right (fun u => u ^ n) r (a := -r) (b := 0)]
            simp [integral_pow]
          rw [hleft, hright]
          have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
            push_cast [Nat.factorial_succ]; ring
          rw [hfac, mul_pow]
          have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp
          ring

private lemma volume_real_crossPolytope_le (n : ℕ) :
    volume.real (crossPolytope n) ≤ (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hpre : crossPolytope n = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (crossPolytopePi n 1) := by
    ext x; rfl
  have hvol : volume (crossPolytope n) ≤ ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [hpre, hmp.measure_preimage (crossPolytopePi_measurableSet n 1).nullMeasurableSet]
    simpa using volume_crossPolytopePi_le n 1 zero_le_one
  rw [Measure.real]
  calc (volume (crossPolytope n)).toReal
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    _ = (2 : ℝ) ^ n / (n.factorial : ℝ) :=
        ENNReal.toReal_ofReal (by positivity)

end Proof

/-- **Linear lower bound (Alexander–Henk–Zvavitch, 2017).**
The linear order $O(n)$ in Koldobsky's discrete slicing inequality is optimal up to a constant
factor: there exists an absolute constant $c > 0$ (witnessed by the unit cross-polytope $B_1^n$
with $c = \frac{1}{2e}$) such that for every $n \ge 2$, there exists a compact, convex,
origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points span $\mathbb{R}^n$
satisfying
$$c n \operatorname{vol}_n(K)^{1/n} |K \cap y^\perp \cap \mathbb{Z}^n| \le |K \cap \mathbb{Z}^n|$$
for every nonzero vector $y \in \mathbb{R}^n$. -/
theorem koldobsky_discrete_slicing_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∃ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K ∧ IsCompact K ∧ (∀ x ∈ K, -x ∈ K) ∧
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
          c * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
            ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) ≤
            ((K ∩ intLattice n).ncard : ℝ) := by
  refine ⟨1 / (2 * Real.exp 1), by positivity, fun n hn => ?_⟩
  refine ⟨crossPolytope n, crossPolytope_convex n, crossPolytope_isCompact n,
    crossPolytope_symm n, crossPolytope_span_top n, fun y _ => ?_⟩
  have hfactor : 1 / (2 * Real.exp 1) * (n : ℝ) *
      (volume.real (crossPolytope n)) ^ ((1 : ℝ) / n) ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hvol_nn : 0 ≤ volume.real (crossPolytope n) := ENNReal.toReal_nonneg
    have hvol_le : volume.real (crossPolytope n) ≤ (2 : ℝ) ^ n / (n.factorial : ℝ) :=
      volume_real_crossPolytope_le n
    have hLHS_nn : 0 ≤ 1 / (2 * Real.exp 1) * (n : ℝ) *
        (volume.real (crossPolytope n)) ^ ((1 : ℝ) / n) := by positivity
    have hpow_le : (1 / (2 * Real.exp 1) * (n : ℝ) *
        (volume.real (crossPolytope n)) ^ ((1 : ℝ) / n)) ^ n ≤ 1 ^ n := by
      rw [mul_pow, mul_pow]
      have hrpow : ((volume.real (crossPolytope n)) ^ ((1 : ℝ) / (n : ℝ))) ^ n =
          volume.real (crossPolytope n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hvol_nn]
        have : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos)
        rw [this, Real.rpow_one]
      rw [hrpow]
      calc (1 / (2 * Real.exp 1)) ^ n * (n : ℝ) ^ n * volume.real (crossPolytope n)
          ≤ (1 / (2 * Real.exp 1)) ^ n * (n : ℝ) ^ n * ((2 : ℝ) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hvol_le (by positivity)
        _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) / Real.exp (n : ℝ) := by
            rw [one_div, inv_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            have hexp : Real.exp (n : ℝ) ≠ 0 := Real.exp_ne_zero _
            have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp
        _ ≤ 1 := by
            rw [div_le_one (Real.exp_pos _)]
            exact Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
        _ = 1 ^ n := by simp
    exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity) hpow_le
  have hncard_le : ((crossPolytope n ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) ≤
      ((crossPolytope n ∩ intLattice n).ncard : ℝ) := by
    have hsub : crossPolytope n ∩ centralHyperplane y ∩ intLattice n ⊆
        crossPolytope n ∩ intLattice n := fun x hx => ⟨hx.1.1, hx.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub (crossPolytope_inter_intLattice_finite n)
  calc 1 / (2 * Real.exp 1) * (n : ℝ) * (volume.real (crossPolytope n)) ^ ((1 : ℝ) / n) *
        ((crossPolytope n ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ)
      ≤ 1 * ((crossPolytope n ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ = ((crossPolytope n ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := one_mul _
    _ ≤ ((crossPolytope n ∩ intLattice n).ncard : ℝ) := hncard_le

end KoldobskyDiscreteSlicing
