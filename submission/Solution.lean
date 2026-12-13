import TURDefinitions
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter TUR

theorem cycle_calibration (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∃! p : State 3 → ℝ, Density p ∧ IsStationary (cycleRate r s) p) ∧
    Density (fun _ : State 3 => (1:ℝ)/3) ∧
    IsStationary (cycleRate r s) (fun _ => (1:ℝ)/3) ∧
    (∀ x y : State 3, (x.val+1)%3 = y.val →
      (1:ℝ)/3 * cycleRate r s x y - (1:ℝ)/3 * cycleRate r s y x = (r-s)/3) ∧
    cycleEntropy r s (fun _ => (1:ℝ)/3) = (r-s) * Real.log (r/s) := by
  have hd : Density (fun _ : State 3 => (1:ℝ)/3) := by
    constructor <;> norm_num [State, Fin.sum_univ_succ]
  have hstat : IsStationary (cycleRate r s) (fun _ => (1:ℝ)/3) := by
    intro x
    fin_cases x <;> norm_num [State, Fin.sum_univ_succ, cycleRate] <;> ring
  refine ⟨⟨_, ⟨hd, hstat⟩, ?_⟩, hd, hstat, ?_, ?_⟩
  · rintro p ⟨⟨_, hsum⟩, hp⟩
    have hzero := hp 0
    have hone := hp 1
    norm_num [State, Fin.sum_univ_succ, cycleRate] at hzero hone hsum
    have hdet : 0 < r^2 + r*s + s^2 := by positivity
    have heq : p 0 = p 1 := by
      apply mul_left_cancel₀ hdet.ne'
      linear_combination s * hzero - r * hone
    have heq' : p 0 = p 2 := by
      apply mul_left_cancel₀ hr.ne'
      linear_combination hzero - s * heq
    funext x
    fin_cases x <;> norm_num <;> linarith
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [cycleRate] <;> ring
  · norm_num [cycleEntropy, State, Fin.sum_univ_succ, cycleRate]
    simp only [mul_div_mul_left _ _ (by norm_num : (1:ℝ)/3 ≠ 0),
      Real.log_div hr.ne' hs.ne', Real.log_div hs.ne' hr.ne']
    ring

namespace ScalarBound
open Real

private theorem ratio {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    arsinh v / v ≤ arsinh u / u := by
  obtain ⟨left, hl, el⟩ := exists_hasDerivAt_eq_slope arsinh
    (fun t => (√(1+t^2))⁻¹) hu continuous_arsinh.continuousOn (fun t _ => hasDerivAt_arsinh t)
  obtain ⟨right, hr, er⟩ := exists_hasDerivAt_eq_slope arsinh
    (fun t => (√(1+t^2))⁻¹) huv continuous_arsinh.continuousOn (fun t _ => hasDerivAt_arsinh t)
  simp only [arsinh_zero, sub_zero] at el
  have h : (arsinh v - arsinh u) / (v-u) ≤ arsinh u / u := by
    rw [← el, ← er]
    apply inv_anti₀ (by positivity)
    exact sqrt_le_sqrt (by nlinarith [hl.1, hl.2, hr.1])
  rw [div_le_div_iff₀ (by linarith) hu] at h
  rw [div_le_div_iff₀ (by linarith) hu]
  linarith

private theorem unit_bound {v : ℝ} (hv : 0 < v) : arsinh v / v ≤ 1 := by
  obtain ⟨pt, _, he⟩ := exists_hasDerivAt_eq_slope arsinh
    (fun t => (√(1+t^2))⁻¹) hv continuous_arsinh.continuousOn (fun t _ => hasDerivAt_arsinh t)
  simp only [arsinh_zero, sub_zero] at he
  rw [← he, inv_le_one_iff₀]
  exact Or.inr (by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ 1 + pt^2 by nlinarith))

private def gap (k t : ℝ) := k*t^2/2 - (t*arsinh t - cosh (arsinh t))

private theorem gap_deriv (k t : ℝ) : HasDerivAt (gap k) (k*t - arsinh t) t := by
  have ht := hasDerivAt_arsinh t
  convert (((hasDerivAt_id' t).pow 2 |>.const_mul k |>.div_const 2).sub
    (((hasDerivAt_id' t).mul ht).sub ht.cosh)) using 1
  · rfl
  · simp only [sinh_arsinh]; norm_num; ring

private theorem gap_min {k v : ℝ} (hv : 0 ≤ v) (hk : k*v = arsinh v)
    (hz : v = 0 → k = 1) (u : ℝ) (hu : 0 ≤ u) : gap k v ≤ gap k u := by
  have hc : Continuous (gap k) := continuous_iff_continuousAt.mpr fun t => (gap_deriv k t).continuousAt
  rcases lt_trichotomy u v with huv | huv | huv
  · obtain ⟨pt, hp, he⟩ := exists_hasDerivAt_eq_slope (gap k) (fun t => k*t - arsinh t)
      huv hc.continuousOn (fun t _ => gap_deriv k t)
    have hpt := hu.trans_lt hp.1
    have h := ratio hpt hp.2
    rw [← hk, mul_div_cancel_right₀ _ (hu.trans_lt huv).ne', le_div_iff₀ hpt] at h
    apply sub_nonpos.mp
    rw [← (eq_div_iff (sub_pos.mpr huv).ne').mp he]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr huv.le)
  · rw [huv]
  · obtain ⟨pt, hp, he⟩ := exists_hasDerivAt_eq_slope (gap k) (fun t => k*t - arsinh t)
      huv hc.continuousOn (fun t _ => gap_deriv k t)
    have h : arsinh pt / pt ≤ k := by
      rcases hv.eq_or_lt with hzero | hpos
      · rw [hz hzero.symm]; exact unit_bound (hv.trans_lt hp.1)
      · simpa [← hk, hpos.ne'] using ratio hpos hp.1
    rw [div_le_iff₀ (hv.trans_lt hp.1)] at h
    apply sub_nonneg.mp
    rw [← (eq_div_iff (sub_pos.mpr huv).ne').mp he]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr huv.le)

private theorem gap_abs (k t : ℝ) : gap k |t| = gap k t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · simp [gap, abs_of_nonpos ht, arsinh_neg]

private theorem scaled_root {a : ℝ} (ha : 0 < a) (t : ℝ) :
    √(a^2+t^2) = a * cosh (arsinh (t/a)) := by
  rw [cosh_arsinh, show 1+(t/a)^2 = (a^2+t^2)/a^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq ha.le]
  field_simp

private theorem bound (j b a : ℝ) (ha : 0 < a) : psi j b a ≤ parabola j b a := by
  let k := if b = 0 then (1:ℝ) else arsinh (b/a) / (b/a)
  have hk : k*(b/a) = arsinh (b/a) := by
    by_cases hb : b = 0
    · simp [hb]
    · simp [k, hb, div_ne_zero hb ha.ne']
  have habs : k*|b/a| = arsinh |b/a| := by
    rcases le_total 0 (b/a) with hb | hb
    · rw [abs_of_nonneg hb, hk]
    · rw [abs_of_nonpos hb, mul_neg, hk, arsinh_neg]
  have hh := gap_min (abs_nonneg _) habs (by simp [k, ha.ne']; aesop) |j/a| (abs_nonneg _)
  rw [gap_abs, gap_abs] at hh
  have hp : parabola j b a = a*k*(j/a-b/a)^2/2 := by
    unfold parabola k
    split <;> rename_i hb
    · subst b; field_simp; ring
    · field_simp
  unfold psi
  rw [hp, scaled_root ha, scaled_root ha, ← hk]
  unfold gap at hh
  rw [← hk] at hh
  nth_rw 1 [show j = a*(j/a) by field_simp]
  linear_combination a * hh

private theorem force (f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    2 * arsinh ((f-b)/(2*√(f*b))) = log (f/b) := by
  have hs : 0 < √(f*b) := by positivity
  have he : (f-b)/(2*√(f*b)) = sinh (log (f/√(f*b))) := by
    rw [sinh_eq, exp_neg, exp_log (by positivity)]
    field_simp
    nlinarith [sq_sqrt (mul_pos hf hb).le]
  rw [he, arsinh_sinh, log_div hf.ne' hs.ne', log_sqrt (by positivity),
    log_mul hf.ne' hb.ne', log_div hf.ne' hb.ne']
  ring

end ScalarBound

theorem edge_parabola :
    (∀ j jbar a : ℝ, 0 < a → psi j jbar a ≤ parabola j jbar a) ∧
    (∀ f b : ℝ, 0 < f → 0 < b →
      2 * Real.arsinh ((f-b)/(2*Real.sqrt (f*b))) = Real.log (f/b)) :=
  ⟨ScalarBound.bound, ScalarBound.force⟩

private theorem scaled_cost (c f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    edgeCost (c*(f-b)) f b ≤ ENNReal.ofReal (((c-1)^2 / 4) * ((f-b)*Real.log (f/b))) := by
  simp only [edgeCost, not_lt.mpr hf.le, not_lt.mpr hb.le, hf.ne', hb.ne',
    or_self, ite_false]
  apply ENNReal.ofReal_le_ofReal
  refine (edge_parabola.1 _ _ _ (by positivity)).trans_eq ?_
  rw [← edge_parabola.2 f b hf hb]
  unfold parabola
  split <;> rename_i he
  · simp [he]
  · field_simp; ring

theorem stationary_trial {n : ℕ} (M : Network n) (c : ℝ) :
    Conservative M (fun x y => c * current M x y) ∧
    jointRate M (M.pi, fun x y => c * current M x y) ≤
      ENNReal.ofReal ((c-1)^2 * entropy M / 4) := by
  have hc : Conservative M (fun x y => c * current M x y) := by
    refine ⟨fun x y => ?_, fun x => ?_, fun x y h => ?_⟩
    · unfold current; ring
    · unfold current
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, M.stationary, sub_self, mul_zero]
    · simp [current, h, (M.bidirectional x y).mp h]
  refine ⟨hc, ?_⟩
  have hd : Density M.pi := ⟨fun x => (M.pi_pos x).le, M.pi_sum⟩
  have pos (x y : State n) (hr : 0 < M.rate x y) :
      0 < M.pi x * M.rate x y ∧ 0 < M.pi y * M.rate y x :=
    ⟨mul_pos (M.pi_pos x) hr, mul_pos (M.pi_pos y) (lt_of_le_of_ne (M.rate_nonneg y x)
      (Ne.symm (mt (M.bidirectional x y).mpr hr.ne')))⟩
  have hn (x y : State n) : 0 ≤ (c-1)^2 / 4 * (if x < y ∧ 0 < M.rate x y then
      current M x y * Real.log (M.pi x * M.rate x y / (M.pi y * M.rate y x)) else 0) := by
    apply mul_nonneg (by positivity)
    split <;> rename_i h
    · obtain ⟨hf, hb⟩ := pos x y h.2
      rw [Real.log_div hf.ne' hb.ne', current]
      rcases le_total (M.pi x * M.rate x y) (M.pi y * M.rate y x) with he | he
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (Real.log_le_log hf he))
      · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (Real.log_le_log hb he))
    · exact le_rfl
  simp only [jointRate, hd, hc, and_self, ite_true]
  rw [show (c-1)^2 * entropy M / 4 = (c-1)^2 / 4 * entropy M by ring, entropy]
  simp only [Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hn x y))]
  apply Finset.sum_le_sum
  intro x _
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hn x y)]
  apply Finset.sum_le_sum
  intro y _
  by_cases hxy : x < y
  · rcases (M.rate_nonneg x y).eq_or_lt with he | he
    · simp [current, he.symm, (M.bidirectional x y).mp he.symm, edgeCost, poissonCost]
    · obtain ⟨hf, hb⟩ := pos x y he
      simp only [hxy, he, and_self, ite_true, current]
      exact scaled_cost c _ _ hf hb
  · simp [hxy]

theorem contracted_parabola {n : ℕ} (M : Network n) (d : Weight n)
    (hm : meanCurrent M d ≠ 0) (j : ℝ) :
    currentRate M d j ≤ ENNReal.ofReal
      (entropy M * (j-meanCurrent M d)^2 / (4 * (meanCurrent M d)^2)) := by
  let c := j / meanCurrent M d
  let trial : Empirical n := (M.pi, fun x y => c * current M x y)
  have eq : contractCurrent d trial = j := by
    calc
      _ = c * meanCurrent M d := by
        simp only [contractCurrent, trial, meanCurrent, Finset.mul_sum, mul_ite, mul_zero,
          mul_left_comm c]
      _ = j := div_mul_cancel₀ _ hm
  refine (iInf_le (fun v : {v : Empirical n // contractCurrent d v = j} => jointRate M v.val)
    ⟨trial, eq⟩).trans ((stationary_trial M c).2.trans_eq ?_)
  congr 1
  unfold c
  field_simp

end

noncomputable section
open TUR
namespace JumpCorrector
variable {n : ℕ} (M : Network n) (d : Weight n)

private theorem pair_sum (flow : Flow n) (hd : ∀ x, flow x x = 0) :
    ∑ x, ∑ y, flow x y = ∑ x, ∑ y, if x < y then flow x y + flow y x else 0 := by
  have he (x y : State n) : flow x y = (if x < y then flow x y else 0) +
      (if y < x then flow x y else 0) := by
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst y; simp [hd]
    · simp [h, not_lt.mpr h.le]
  calc
    _ = ∑ x, ∑ y, ((if x < y then flow x y else 0) + (if y < x then flow x y else 0)) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => he x y
    _ = _ := by
      have split_sum (x y : State n) : (if x < y then flow x y + flow y x else 0) =
          (if x < y then flow x y else 0) + (if x < y then flow y x else 0) := by split <;> simp
      simp only [split_sum, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm

def corrected (pot : State n → ℝ) : Weight n where
  val x y := d.val x y + (pot y - pot x)
  antisymm x y := by rw [d.antisymm x y]; ring

def drift (x : State n) := ∑ y, M.rate x y * d.val x y

def noise := ∑ x, ∑ y, M.pi x * M.rate x y * (d.val x y)^2

theorem mean_drift : ∑ x, M.pi x * drift M d x = meanCurrent M d := by
  simp only [drift, Finset.mul_sum, ← mul_assoc]
  rw [pair_sum _ (by simp [M.diagonal])]
  unfold meanCurrent
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · rw [d.antisymm x y, current]; ring
  · rfl

theorem gradient_sum (pot : State n → ℝ) :
    ∑ x, M.pi x * (∑ y, M.rate x y * (pot y - pot x)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun x y => M.pi x * M.rate x y * pot y)]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, M.stationary]

theorem mean_corrected (pot : State n → ℝ) :
    meanCurrent M (corrected d pot) = meanCurrent M d := by
  rw [← mean_drift, ← mean_drift]
  simp only [drift, corrected, mul_add, Finset.sum_add_distrib, gradient_sum, add_zero]

private theorem ordered_log {f b : ℝ} (hb : 0 < b) (hle : b ≤ f) :
    2*(f-b)^2 ≤ (f+b)*((f-b)*Real.log (f/b)) := by
  have h := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hle) hb.le)
  rw [show 1 + (f-b)/b = f/b by field_simp; ring,
      show 2*((f-b)/b)/((f-b)/b+2) = 2*(f-b)/(f+b) by
        rw [show (f-b)/b+2 = (f+b)/b by field_simp; ring]; field_simp] at h
  rw [div_le_iff₀ (by linarith)] at h
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hle)]

private theorem flux_bound {f b : ℝ} (hf : 0 < f) (hb : 0 < b) :
    2*(f-b)^2 ≤ (f+b)*((f-b)*Real.log (f/b)) := by
  rcases le_total b f with h | h
  · exact ordered_log hb h
  · have hp := ordered_log hf h
    rw [Real.log_div hb.ne' hf.ne'] at hp
    rw [Real.log_div hf.ne' hb.ne']
    linarith

theorem noise_bound : 2*(meanCurrent M d)^2 ≤ noise M d * entropy M := by
  let energy (x y : State n) := if x < y then
    (M.pi x * M.rate x y + M.pi y * M.rate y x) * (d.val x y)^2 else 0
  let loss (x y : State n) := if x < y ∧ 0 < M.rate x y then
    current M x y * Real.log (M.pi x * M.rate x y / (M.pi y * M.rate y x)) else 0
  let work (x y : State n) := if x < y then d.val x y * current M x y else 0
  have en (x y) : 0 ≤ energy x y := by
    unfold energy; split
    · exact mul_nonneg (add_nonneg (mul_nonneg (M.pi_pos x).le (M.rate_nonneg x y))
        (mul_nonneg (M.pi_pos y).le (M.rate_nonneg y x))) (sq_nonneg _)
    · exact le_rfl
  have edge (x y) : 0 ≤ loss x y ∧ (work x y)^2 ≤ energy x y * (loss x y / 2) := by
    by_cases hxy : x < y
    · rcases (M.rate_nonneg x y).eq_or_lt with he | he
      · simp [loss, work, current, he.symm, (M.bidirectional x y).mp he.symm]
      have hf := mul_pos (M.pi_pos x) he
      have hb := mul_pos (M.pi_pos y) ((M.rate_nonneg y x).lt_of_ne
        (Ne.symm (mt (M.bidirectional x y).mpr he.ne')))
      have hp := flux_bound hf hb
      simp only [loss, work, energy, current, hxy, he, and_self, ite_true]
      constructor
      · exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hp) (add_pos hf hb)
      · linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (d.val x y))]
    · simp [loss, work, hxy]
  have heq : noise M d = ∑ x, ∑ y, energy x y := by
    unfold noise
    rw [pair_sum _ (by simp [M.diagonal])]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold energy
    split
    · rw [d.antisymm x y]; ring
    · rfl
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => ∑ y, work x y) (f := fun x => ∑ y, energy x y)
    (g := fun x => ∑ y, loss x y / 2)
    (fun x _ => Finset.sum_nonneg fun y _ => en x y)
    (fun x _ => Finset.sum_nonneg fun y _ => div_nonneg (edge x y).1 (by norm_num))
    (fun x _ => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun y _ => en x y) (fun y _ => div_nonneg (edge x y).1 (by norm_num)) (fun y _ => (edge x y).2))
  simp only [← Finset.sum_div] at cs
  rw [heq]
  change 2*(∑ x, ∑ y, work x y)^2 ≤ _ * (∑ x, ∑ y, loss x y)
  linarith

def pinned : (State n → ℝ) →ₗ[ℝ] (State n → ℝ) where
  toFun pot x := (∑ y, M.rate x y * (pot y - pot x)) + pot ⟨0, M.nonempty⟩
  map_add' first second := by
    funext x
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' scale pot := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub, mul_add,
      Finset.mul_sum, mul_left_comm scale]

theorem pinned_injective : Function.Injective (pinned M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro pot he
  have hv (x) : ∑ y, M.rate x y * (pot y - pot x) = -pot ⟨0, M.nonempty⟩ :=
    eq_neg_of_add_eq_zero_left (congrFun he x)
  have hz := gradient_sum M pot
  simp only [hv, ← Finset.sum_mul, M.pi_sum, one_mul, neg_eq_zero] at hz
  have : Nonempty (State n) := ⟨⟨0, M.nonempty⟩⟩
  obtain ⟨root, _, hmax⟩ := Finset.exists_max_image Finset.univ pot Finset.univ_nonempty
  have const (x) : pot x = pot root := by
    induction M.irreducible root x with
    | refl => rfl
    | @tail prev last _ edge ih =>
      have hsum := hv prev
      rw [hz, neg_zero] at hsum
      have hsign (y) (_ : y ∈ Finset.univ) : M.rate prev y * (pot y - pot prev) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (M.rate_nonneg _ _) (sub_nonpos.mpr
          (ih.symm ▸ hmax y (Finset.mem_univ y)))
      have heq := (Finset.sum_eq_zero_iff_of_nonpos hsign).mp hsum last (Finset.mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (ne_of_gt edge))).trans ih
  funext x
  exact (const x).trans ((const ⟨0, M.nonempty⟩).symm.trans hz)

theorem corrected_noise : ∃ pot : State n → ℝ,
    (∀ x, drift M (corrected d pot) x = meanCurrent M d) ∧
    0 ≤ noise M (corrected d pot) ∧
    2*(meanCurrent M d)^2 ≤ noise M (corrected d pot) * entropy M := by
  obtain ⟨pot, he⟩ := LinearMap.surjective_of_injective (pinned_injective M) (fun x => -drift M d x)
  have hc (x) : drift M (corrected d pot) x = -pot ⟨0, M.nonempty⟩ := by
    have hp : (∑ y, M.rate x y * (pot y - pot x)) + pot ⟨0, M.nonempty⟩ = -drift M d x :=
      congrFun he x
    simp only [drift, corrected, mul_add, Finset.sum_add_distrib] at hp ⊢
    linarith
  have hav := mean_drift M (corrected d pot)
  simp only [hc, ← Finset.sum_mul, M.pi_sum, one_mul, mean_corrected] at hav
  refine ⟨pot, fun x => (hc x).trans hav, ?_, ?_⟩
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (M.pi_pos x).le (M.rate_nonneg x y)) (sq_nonneg _)
  · simpa only [mean_corrected] using noise_bound M (corrected d pot)

open MeasureTheory Filter

theorem measurable_jump : Measurable (jumpSum d) := by
  intro set hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  have hm : Measurable (fun h : History n m => jumpSum d ⟨m, h⟩) :=
    measurable_from_prod_countable_right fun states =>
      measurable_const (a := jumpSum d ⟨m, (states, 0)⟩)
  exact hm hs

theorem jump_diff (pot : State n → ℝ) (h : TUR.Path n) :
    jumpSum (corrected d pot) h - jumpSum d h =
      pot (h.2.1 (Fin.last h.1)) - pot (h.2.1 0) := by
  simp only [jumpSum, corrected, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_sub_cancel_left]
  have he := (Fin.sum_univ_succ (fun i => pot (h.2.1 i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => pot (h.2.1 i)))
  linarith

private theorem sq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : Integrable (fun h => f h ^ 2) μ := by
  simpa only [sq, Pi.mul_def] using hf.integrable_mul hf

private theorem variance_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {first second : α → ℝ}
    (hf : MemLp first 2 μ) (hg : MemLp second 2 μ) {bound : ℝ}
    (hb : ∀ h, |first h - second h| ≤ bound) {scale : ℝ} (hs : 0 < scale) :
    |(∫ h, first h ^ 2 ∂μ) - (∫ h, second h ^ 2 ∂μ)| ≤
      (∫ h, second h ^ 2 ∂μ) / scale + (scale+1)*bound^2 := by
  have hi := sq_integrable hf
  have hj := sq_integrable hg
  rw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have he (h : α) : |first h ^ 2 - second h ^ 2| ≤
      second h ^ 2 / scale + (scale+1)*bound^2 := by
    have hd := sq_le_sq.mpr ((hb h).trans (le_abs_self _))
    rw [abs_le]
    constructor
    · rw [← neg_le_neg_iff, neg_neg, ← sub_le_iff_le_add, le_div_iff₀ hs]
      nlinarith only [sq_nonneg (second h + scale*(first h - second h)),
        mul_le_mul_of_nonneg_left hd (sq_nonneg scale), mul_nonneg hs.le (sq_nonneg (first h-second h)),
        mul_nonneg hs.le (sq_nonneg bound)]
    · rw [← sub_le_iff_le_add, le_div_iff₀ hs]
      nlinarith only [sq_nonneg (second h - scale*(first h - second h)),
        mul_le_mul_of_nonneg_left hd (sq_nonneg scale), mul_le_mul_of_nonneg_left hd hs.le]
  refine (integral_mono (hi.sub hj).abs ((hj.div_const scale).add
    (integrable_const ((scale+1)*bound^2))) he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hj.div_const scale) (integrable_const _), integral_div, integral_const]
  simp

theorem variance_limit (pot : State n → ℝ)
    (hm : ∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
        MemLp (jumpSum (corrected d pot)) 2 (pathLaw M T) ∧
        pathVariance M (corrected d pot) T = T * noise M (corrected d pot)) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
      MemLp (jumpSum d) 2 (pathLaw M T)) ∧
    Tendsto (fun T => pathVariance M d T / T) atTop (nhds (noise M (corrected d pot))) := by
  let w := corrected d pot
  have : Nonempty (State n) := ⟨⟨0, M.nonempty⟩⟩
  obtain ⟨root, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => |pot x|)
    Finset.univ_nonempty
  let bound := 2 * |pot root|
  have hb (h : TUR.Path n) : |jumpSum w h - jumpSum d h| ≤ bound := by
    rw [show w = corrected d pot from rfl, jump_diff]
    exact (abs_sub _ _).trans ((add_le_add (hmax _ (Finset.mem_univ _))
      (hmax _ (Finset.mem_univ _))).trans_eq (two_mul _).symm)
  have hmem (T : ℝ) (ht : 0 ≤ T) : MemLp (jumpSum d) 2 (pathLaw M T) := by
    obtain ⟨hprob, hw, _⟩ := hm T ht
    have hdiff : MemLp (jumpSum w - jumpSum d) 2 (pathLaw M T) :=
      MemLp.of_bound ((measurable_jump w).sub (measurable_jump d)).aestronglyMeasurable
        bound (Eventually.of_forall fun h => by simpa using hb h)
    simpa only [w,sub_sub_cancel] using hw.sub hdiff
  refine ⟨fun T ht => ⟨(hm T ht).1, hmem T ht⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := noise M w + 2*(2*bound)^2)).div_atTop Real.tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  have ht' : 0 < T := by linarith
  obtain ⟨hprob, hw, hvar⟩ := hm T ht'.le
  have hd := hmem T ht'.le
  have hmean : |pathMean M w T - pathMean M d T| ≤ bound := by
    unfold pathMean
    rw [← integral_sub (hw.integrable (by norm_num)) (hd.integrable (by norm_num))]
    simpa using norm_integral_le_of_norm_le_const (μ := pathLaw M T)
      (f := fun h => jumpSum w h - jumpSum d h) (C := bound)
      (Eventually.of_forall fun h => by simpa using hb h)
  have hs : 0 < Real.sqrt T := by positivity
  have err : |pathVariance M d T - pathVariance M w T| ≤
      pathVariance M w T / Real.sqrt T + (Real.sqrt T + 1)*(2*bound)^2 := by
    refine variance_error (pathLaw M T) (hd.sub (memLp_const (pathMean M d T)))
      (hw.sub (memLp_const (pathMean M w T))) ?_ hs
    intro h
    simp only [Pi.sub_apply]
    rw [abs_sub_comm, sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb h) hmean)
  rw [hvar] at err
  rw [Real.norm_eq_abs, div_sub' ht'.ne', abs_div, abs_of_pos ht']
  apply (div_le_div_of_nonneg_right err ht'.le).trans
  have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt ht
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show Real.sqrt T ≤ T by
    nlinarith [Real.sq_sqrt ht'.le]) (sq_nonneg (2*bound)),
    congrArg (fun v => v * (2*bound)^2) (Real.sq_sqrt ht'.le)]

theorem tur_of_constant_drift_moments
    (moments : ∀ w : Weight n, (∀ x, drift M w x = meanCurrent M w) →
      ∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
        MemLp (jumpSum w) 2 (pathLaw M T) ∧ pathVariance M w T = T * noise M w) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
      MemLp (jumpSum d) 2 (pathLaw M T)) ∧
    ∃ D : ℝ, 0 ≤ D ∧
      Tendsto (fun T => pathVariance M d T / T) atTop (nhds D) ∧
      2 * (meanCurrent M d)^2 ≤ D * entropy M := by
  obtain ⟨pot, hdrift, hn, htur⟩ := corrected_noise M d
  obtain ⟨hp,hv⟩ := variance_limit M d pot (moments _ (by simpa only [mean_corrected] using hdrift))
  exact ⟨hp, _, hn, hv, htur⟩

end JumpCorrector
end

noncomputable section
open TUR MeasureTheory
open scoped Matrix.Norms.Operator
namespace JumpBridge
variable {n : ℕ} (M : Network n) (d : Weight n)

theorem tilted_zero (T : ℝ) : tiltedMoment M d T 0 = 1 := by
  let ones : Matrix (State n) (State n) ℝ := fun _ _ => 1
  have hrow (x : State n) : ∑ y, tilted M d 0 x y = 0 := by
    have he (y) : tilted M d 0 x y = M.rate x y - if x = y then exitRate M x else 0 := by
      by_cases h : x = y
      · subst y; simp [tilted, M.diagonal]
      · simp [tilted, h]
    simp [he, Finset.sum_sub_distrib, exitRate]
  have hc : SemiconjBy ones 0 (T • tilted M d 0) := by
    unfold SemiconjBy
    rw [mul_zero, Matrix.smul_mul]
    ext x y
    rw [Matrix.smul_apply, Matrix.mul_apply]
    simp [ones, hrow]
  have he := hc.exp_right
  unfold SemiconjBy at he
  rw [NormedSpace.exp_zero, mul_one] at he
  have hs (x : State n) : ∑ y, NormedSpace.exp (T • tilted M d 0) x y = 1 := by
    have hx := Matrix.ext_iff.mpr he.symm x x
    rw [Matrix.mul_apply] at hx
    simp only [ones, mul_one] at hx
    exact hx
  simp only [tiltedMoment, ← Finset.mul_sum, hs, mul_one, M.pi_sum]

theorem finite_moments (T : ℝ)
    (he : ∀ z, Integrable (fun h => Real.exp (z * jumpSum d h)) (pathLaw M T) ∧
      mgf M d T z = tiltedMoment M d T z) :
    IsProbabilityMeasure (pathLaw M T) ∧ MemLp (jumpSum d) 2 (pathLaw M T) := by
  have hz := (he 0).2.trans (tilted_zero M d T)
  have hi : 0 ∈ interior (ProbabilityTheory.integrableExpSet (jumpSum d) (pathLaw M T)) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.Eventually.of_forall fun z => (he z).1
  constructor
  · constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [mgf, integral_const, Measure.real] using hz
  · simpa using ProbabilityTheory.memLp_of_mem_interior_integrableExpSet hi 2

end JumpBridge
end

noncomputable section
open MeasureTheory Filter TUR
open scoped ENNReal Matrix.Norms.Operator
namespace Dyson
variable {n m : ℕ} (M : Network n) (d : Weight n) (z : ℝ)

abbrev Seq (n m : ℕ) := Fin (m+1) → State n
abbrev Times (m : ℕ) := Fin m → ℝ
abbrev times (m : ℕ) := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
def last (xs : Seq n m) := xs (Fin.last m)
def append {α : Type} (xs : Fin m → α) (v : α) : Fin (m+1) → α :=
  Fin.snoc (α := fun _ => α) xs v
@[simp] theorem app_cast {α : Type} (xs : Fin m → α) (v : α) (i : Fin m) :
    append xs v i.castSucc = xs i := Fin.snoc_castSucc _ _ _
@[simp] theorem app_last {α : Type} (xs : Fin m → α) (v : α) :
    append xs v (Fin.last m) = v := Fin.snoc_last _ _

theorem valid_split (T s : ℝ) (ts : Times m) : validTimes T (append ts s) ↔
    s ∈ Set.Ioo 0 T ∧ validTimes s ts := by
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨by simpa [Set.mem_Ioo] using hb (Fin.last m), fun i => ⟨?_, ?_⟩, ?_⟩
    · simpa using (hb i.castSucc).1
    · simpa using hm (Fin.castSucc_lt_last i)
    · intro i j hij
      simpa using hm (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rintro ⟨⟨hs, ht⟩, hb, hm⟩
    constructor
    · rw [Fin.forall_fin_succ']
      simpa using And.intro (fun i => And.intro (hb i).1 ((hb i).2.trans ht)) (And.intro hs ht)
    · intro i j
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp [(hb i).2]
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact fun h => (not_lt_of_ge (Fin.le_last _) h).elim
        | cast i => simpa using @hm i j

theorem hold_cast (T s : ℝ) (ts : Times m) (i : Fin (m+1)) :
    holdingTime T (append ts s) i.castSucc = holdingTime s ts i := by
  simp only [holdingTime, Fin.val_castSucc, dite_eq_left i.isLt]
  congr 1
  split
  · exact app_cast ts s ⟨i.val-1, by omega⟩
  · rfl

def jump (x y : State n) := M.rate x y * Real.exp (z * d.val x y)
def surv (y : State n) (t : ℝ) := Real.exp (-exitRate M y * t)
def mass (T : ℝ) (xs : Seq n m) (ts : Times m) :=
  pathDensity M T (xs,ts) * ENNReal.ofReal (Real.exp (z * jumpSum d ⟨m,xs,ts⟩))

theorem jump_nn (x y) : 0 ≤ jump M d z x y :=
  mul_nonneg (M.rate_nonneg x y) (Real.exp_pos _).le

theorem split_mass (T s : ℝ) (xs : Seq n m) (ts : Times m) (y : State n) :
    mass M d z T (append xs y) (append ts s) =
    if s ∈ Set.Ioo 0 T then mass M d z s xs ts *
      ENNReal.ofReal (jump M d z (last xs) y * surv M y (T-s)) else 0 := by
  have hlast : holdingTime T (append ts s) (Fin.last (m+1)) = T-s := by
    simp [holdingTime]; exact app_last ts s
  have hzero : append xs y 0 = xs 0 := app_cast xs y 0
  have hsucc (i : Fin m) : append xs y i.castSucc.succ = xs i.succ := app_cast xs y i.succ
  unfold mass pathDensity
  dsimp only
  split <;> rename_i hh
  · obtain ⟨hs,hv⟩ := (valid_split T s ts).mp hh.2
    rw [ite_eq_left hs, ite_eq_left ⟨hs.1.le,hv⟩]
    simp only [jumpSum, Fin.prod_univ_castSucc (n := m), Fin.sum_univ_castSucc (n := m+1),
      Fin.sum_univ_castSucc (n := m), app_cast, hsucc, Fin.succ_last, app_last, hzero,
      hold_cast, hlast, jump, surv, last]
    have hp : 0 ≤ M.pi (xs 0) := (M.pi_pos _).le
    have hr := M.rate_nonneg (xs (Fin.last m)) y
    have hprod : 0 ≤ ∏ i : Fin m, M.rate (xs i.castSucc) (xs i.succ) :=
      Finset.prod_nonneg fun _ _ => M.rate_nonneg _ _
    rw [neg_add, Real.exp_add, mul_add z, Real.exp_add, neg_mul]
    simp only [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hr, ENNReal.ofReal_mul hprod,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (mul_nonneg hp hprod),
      ENNReal.ofReal_mul (mul_nonneg hp (mul_nonneg hprod hr)),
      ENNReal.ofReal_mul (mul_nonneg hr (Real.exp_pos _).le)]
    ring
  · by_cases hs : s ∈ Set.Ioo 0 T
    · have hv : ¬ validTimes s ts := fun hv => hh ⟨hs.1.le.trans hs.2.le, (valid_split T s ts).mpr ⟨hs, hv⟩⟩
      simp [hs,hv]
    · simp [hs]

theorem dens_meas (T : ℝ) : Measurable (pathDensity M T (m := m)) := by
  apply measurable_from_prod_countable_right
  intro xs
  unfold pathDensity
  apply Measurable.ite
  · simp only [validTimes, StrictMono, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.const _).inter ((MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter ?_)
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · have hm (i : Fin (m+1)) : Measurable (fun ts : Times m => holdingTime T ts i) := by
      unfold holdingTime
      split <;> split <;> fun_prop
    dsimp only
    fun_prop
  · exact measurable_const

theorem mass_meas (T : ℝ) (xs : Seq n m) : Measurable (mass M d z T xs) :=
  ((dens_meas M T).comp (measurable_const.prodMk measurable_id)).mul
    (measurable_const (a := ENNReal.ofReal (Real.exp (z * jumpSum d ⟨m,xs,0⟩))))

def layer (T : ℝ) (m : ℕ) (g : State n → ℝ≥0∞) :=
  ∑ xs : Seq n m, (∫⁻ ts, mass M d z T xs ts ∂times m) * g (last xs)

theorem layer_zero (T : ℝ) (ht : 0 ≤ T) (g : State n → ℝ≥0∞) :
    layer M d z T 0 g = ∑ y, ENNReal.ofReal (M.pi y * surv M y T) * g y := by
  have hv (ts : Times 0) : validTimes T ts :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  unfold layer
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin 1 => State n)), Fintype.sum_prod_type]
  have hs (x : State n) : Fin.snoc (α := fun _ : Fin 1 => State n) default x 0 = x :=
    app_last _ _
  simp [times, mass, pathDensity, jumpSum, ht, hv, holdingTime,
    surv, last, Fin.snocEquiv, neg_mul, Fin.last_zero, hs]

theorem time_split (f : Times (m+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ts, f ts ∂times (m+1)) = ∫⁻ s, ∫⁻ ts, f (append ts s) ∂times m := by
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  have hp : MeasurePreserving eqv (times (m+1)) (volume.prod (times m)) :=
    measurePreserving_piFinSuccAbove _ _
  have he (s : ℝ) (ts : Times m) : eqv.symm (s,ts) = append ts s := by
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    apply Prod.ext
    · exact (app_last ts s).symm
    · funext i
      change ts i = append ts s ((Fin.last m).succAbove i)
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _), app_cast]
  rw [← (hp.symm eqv).lintegral_comp_emb eqv.symm.measurableEmbedding f,
    lintegral_prod (fun a => f (eqv.symm a)) (hf.comp eqv.symm.measurable).aemeasurable]
  simp only [he]

theorem layer_succ (T : ℝ) (g : State n → ℝ≥0∞) :
    layer M d z T (m+1) g = ∑ y, (∫⁻ s in Set.Ioo 0 T,
      layer M d z s m (fun x => ENNReal.ofReal (jump M d z x y * surv M y (T-s)))) * g y := by
  unfold layer
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+2) => State n)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ xs : Seq n m, (∫⁻ ts, mass M d z T (append xs y) ts ∂times (m+1)) *
    g (append xs y (Fin.last (m+1)))) = _
  simp only [app_last, ← Finset.sum_mul]
  congr 1
  have hm (xs : Seq n m) : Measurable (fun v : ℝ × Times m =>
      mass M d z T (append xs y) (append v.2 v.1)) := by
    apply (mass_meas M d z T _).comp
    apply Measurable.of_eval
    intro i
    induction i using Fin.lastCases with
    | last => simp; fun_prop
    | cast i => simp; fun_prop
  simp_rw [time_split _ (mass_meas M d z T _)]
  rw [← lintegral_finsetSum _ (fun xs _ => (hm xs).lintegral_prod_right),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Ioo 0 T
  · simp only [Set.indicator_of_mem hs, split_mass, hs, ite_true,
      lintegral_mul_const _ (mass_meas M d z s _)]
  · simp [split_mass, hs]

def feed (f : State n → ℝ → ℝ) (y : State n) (s : ℝ) :=
  ∑ x, f x s * jump M d z x y

def term : ℕ → State n → ℝ → ℝ
  | 0, y, T => M.pi y * surv M y T
  | k+1, y, T => surv M y T * ∫ s in (0:ℝ)..T,
      feed M d z (term k) y s * Real.exp (exitRate M y * s)

theorem term_cont (k : ℕ) (y : State n) : Continuous (term M d z k y) := by
  induction k generalizing y with
  | zero => simp only [show term M d z 0 y = _ from funext (term.eq_1 M d z y), surv]; fun_prop
  | succ k ih =>
    have hc : Continuous (fun s => feed M d z (term M d z k) y s * Real.exp (exitRate M y * s)) := by
      unfold feed; fun_prop
    change Continuous (fun T => term M d z (k+1) y T)
    simp only [term, surv]
    exact Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun T =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 T)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt)

theorem term_nn (k : ℕ) (y : State n) (T : ℝ) (ht : 0 ≤ T) : 0 ≤ term M d z k y T := by
  induction k generalizing y T with
  | zero => exact mul_nonneg (M.pi_pos _).le (Real.exp_pos _).le
  | succ k ih =>
    rw [term]
    refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (ih x s hs.1) (jump_nn M d z x y))
        (Real.exp_pos _).le)

theorem layer_term (k : ℕ) (T : ℝ) (ht : 0 ≤ T) (g : State n → ℝ≥0∞) :
    layer M d z T k g = ∑ y, ENNReal.ofReal (term M d z k y T) * g y := by
  induction k generalizing T g with
  | zero => exact layer_zero M d z T ht g
  | succ k ih =>
    rw [layer_succ]
    refine Finset.sum_congr rfl fun y _ => congrArg (· * g y) ?_
    let f := fun s => surv M y T * (feed M d z (term M d z k) y s * Real.exp (exitRate M y * s))
    have hc : Continuous f := by
      have := term_cont M d z k
      unfold f feed; fun_prop
    have hn (s : ℝ) (hs : s ∈ Set.Ioo 0 T) : 0 ≤ f s :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (term_nn M d z k x s hs.1.le) (jump_nn M d z x y)) (Real.exp_pos _).le)
    rw [term, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
        (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          ((ae_restrict_mem measurableSet_Ioo).mono hn)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [ih s hs.1.le]
    have he : f s = ∑ x, term M d z k x s * (jump M d z x y * surv M y (T-s)) := by
      simp only [f, feed, Finset.sum_mul, Finset.mul_sum, surv]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]; simp only [neg_mul, neg_neg]; ring
    change _ = ENNReal.ofReal (f s)
    rw [he, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (term_nn M d z k x s hs.1.le)
      (mul_nonneg (jump_nn M d z x y) (show 0 ≤ surv M y (T-s) from (Real.exp_pos _).le)))]
    simp only [ENNReal.ofReal_mul (term_nn M d z k _ s hs.1.le)]

end Dyson
end

noncomputable section
open MeasureTheory Filter TUR
open scoped ENNReal Matrix.Norms.Operator
namespace Dyson
variable {n : ℕ} (M : Network n) (d : Weight n) (z : ℝ)

def row (y : State n) (T : ℝ) := ∑ x, M.pi x * NormedSpace.exp (T • tilted M d z) x y

theorem row_init (y : State n) : row M d z y 0 = M.pi y := by
  simp [row, Matrix.one_apply]

theorem row_deriv (y : State n) (T : ℝ) :
    HasDerivAt (row M d z y) (feed M d z (row M d z) y T - exitRate M y * row M d z y T) T := by
  let mat := tilted M d z
  let ev (x : State n) : Matrix (State n) (State n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A x y, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hd (x : State n) : HasDerivAt (fun t : ℝ => M.pi x * NormedSpace.exp (t • mat) x y)
      (M.pi x * (NormedSpace.exp (T • mat) * mat) x y) T :=
    ((ev x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt T
      (hasDerivAt_exp_smul_const mat T)).const_mul _
  have hm (x) : mat x y = jump M d z x y - if x = y then exitRate M y else 0 := by
    by_cases h : x = y
    · subst x; simp [mat, tilted, jump, M.diagonal]
    · simp [mat, tilted, jump, h]
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hd x) using 1
  · rfl
  simp only [Matrix.mul_apply, hm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, feed, row, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mat, mul_assoc, mul_left_comm (exitRate M y), mul_comm (exitRate M y)]

def step (f : State n → ℝ → ℝ) (y : State n) (T : ℝ) :=
  surv M y T * ∫ s in (0:ℝ)..T, feed M d z f y s * Real.exp (exitRate M y * s)

theorem volterra (f : State n → ℝ → ℝ) (hi : ∀ y, f y 0 = M.pi y)
    (hd : ∀ y t, HasDerivAt (f y) (feed M d z f y t - exitRate M y * f y t) t)
    (y : State n) (T : ℝ) : f y T = M.pi y * surv M y T + step M d z f y T := by
  have hc (x) : Continuous (f x) := continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt
  have he (s : ℝ) : HasDerivAt (fun t => f y t * Real.exp (exitRate M y * t))
      (feed M d z f y s * Real.exp (exitRate M y * s)) s := by
    convert (hd y s).mul ((hasDerivAt_id' s).const_mul (exitRate M y)).exp using 1
    ring
  unfold step surv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (Continuous.intervalIntegrable (by unfold feed; fun_prop) _ _), hi, mul_zero, Real.exp_zero,
    mul_one, neg_mul, Real.exp_neg]
  field_simp
  ring

def approx (k : ℕ) (y : State n) (T : ℝ) := ∑ i ∈ Finset.range k, term M d z i y T

theorem approx_cont (k : ℕ) (y : State n) : Continuous (approx M d z k y) :=
  continuous_finsetSum _ fun i _ => term_cont M d z i y

theorem approx_next (k : ℕ) (y : State n) (T : ℝ) :
    approx M d z (k+1) y T = M.pi y * surv M y T + step M d z (approx M d z k) y T := by
  unfold approx step
  rw [Finset.sum_range_succ', add_comm]
  simp only [term]
  congr 1
  have hc (i) : Continuous (fun s => feed M d z (term M d z i) y s * Real.exp (exitRate M y * s)) := by
    have := term_cont M d z i
    unfold feed; fun_prop
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
  simp only [feed, Finset.sum_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact Finset.sum_comm

theorem step_error (f g : State n → ℝ → ℝ) (hf : ∀ x, Continuous (f x))
    (hg : ∀ x, Continuous (g x)) (y : State n) (T : ℝ) (ht : 0 ≤ T)
    {B C : ℝ} (hc : 0 ≤ C) (hb : 2 * (∑ x, jump M d z x y) ≤ B)
    (he : ∀ s ∈ Set.Icc 0 T, ∀ x, |f x s - g x s| ≤ C * Real.exp (B*s)) :
    |step M d z f y T - step M d z g y T| ≤ C/2 * Real.exp (B*T) := by
  have cf : Continuous (fun s => feed M d z f y s * Real.exp (exitRate M y * s)) := by
    unfold feed; fun_prop
  have cg : Continuous (fun s => feed M d z g y s * Real.exp (exitRate M y * s)) := by
    unfold feed; fun_prop
  have cb : Continuous (fun s => C/2 * (Real.exp (B*s) * B)) := by fun_prop
  unfold step
  rw [← mul_sub, ← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ((intervalIntegral.integral_mono_on ht
    ((continuous_const.mul (cf.sub cg)).abs.intervalIntegrable _ _) (cb.intervalIntegrable _ _) ?_).trans ?_)
  · intro s hs
    simp only [Pi.mul_apply, Pi.sub_apply, surv]
    rw [← sub_mul, mul_left_comm, ← Real.exp_add (x := -exitRate M y*T)]
    have hn : 0 ≤ exitRate M y := Finset.sum_nonneg fun _ _ => M.rate_nonneg _ _
    have hs' : Real.exp (-exitRate M y*T + exitRate M y*s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hs').trans ?_
    unfold feed
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun x =>
      C * Real.exp (B*s) * jump M d z x y) fun x _ => ?_).trans ?_)
    · rw [← sub_mul, abs_mul, abs_of_nonneg (jump_nn M d z x y)]
      exact mul_le_mul_of_nonneg_right (he s hs x) (jump_nn M d z x y)
    · rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hc (Real.exp_pos (B*s)).le)]
  · have hd (s : ℝ) : HasDerivAt (fun t => C/2 * Real.exp (B*t))
        (C/2 * (Real.exp (B*s) * B)) s := by
      simpa using (((hasDerivAt_id' s).const_mul B).exp.const_mul (C/2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (cb.intervalIntegrable _ _)]
    exact sub_le_self _ (by positivity)

theorem convergence (f : State n → ℝ → ℝ) (hi : ∀ y, f y 0 = M.pi y)
    (hd : ∀ y t, HasDerivAt (f y) (feed M d z f y t - exitRate M y * f y t) t)
    (T : ℝ) (ht : 0 ≤ T) (y : State n) :
    Tendsto (fun k => approx M d z k y T) atTop (nhds (f y T)) := by
  have hf (x) : Continuous (f x) := continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (f := fun t x => f x t) (continuous_pi hf).continuousOn
  have hc0 := (norm_nonneg _).trans (hc 0 ⟨le_rfl,ht⟩)
  let B := ∑ v, 2 * ∑ x, jump M d z x v
  have hn (v) (_ : v ∈ Finset.univ) : 0 ≤ 2 * ∑ x, jump M d z x v :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => jump_nn M d z _ _)
  have hb : 0 ≤ B := Finset.sum_nonneg hn
  have bound (k : ℕ) (t : ℝ) (ht' : t ∈ Set.Icc 0 T) (v : State n) :
      |approx M d z k v t - f v t| ≤ C * (1/2:ℝ)^k * Real.exp (B*t) := by
    induction k generalizing t v with
    | zero =>
      simp only [approx, Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg, pow_zero, mul_one]
      have hv : |f v t| ≤ C := by simpa using (norm_le_pi_norm (fun x => f x t) v).trans (hc t ht')
      exact hv.trans (le_mul_of_one_le_right hc0 (Real.one_le_exp_iff.mpr (mul_nonneg hb ht'.1)))
    | succ k ih =>
      rw [approx_next, volterra M d z f hi hd v t, add_sub_add_left_eq_sub, pow_succ,
        ← mul_assoc, mul_one_div]
      exact step_error M d z _ _ (approx_cont M d z k) hf v t ht'.1 (by positivity)
        (Finset.single_le_sum hn (Finset.mem_univ v)) (fun s hs => ih s ⟨hs.1,hs.2.trans ht'.2⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))).mul_const (Real.exp (B*T))
  rw [mul_zero,zero_mul] at hlim
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa using bound k T ⟨ht,le_rfl⟩ y) hlim

theorem row_limit (T : ℝ) (ht : 0 ≤ T) (y : State n) :
    Tendsto (fun k => approx M d z k y T) atTop (nhds (row M d z y T)) :=
  convergence M d z _ (row_init M d z) (row_deriv M d z) T ht y

theorem row_nn (T : ℝ) (ht : 0 ≤ T) (y : State n) : 0 ≤ row M d z y T :=
  ge_of_tendsto (row_limit M d z T ht y) (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => term_nn M d z _ y T ht)

theorem row_zero (T : ℝ) (ht : 0 ≤ T) (y : State n) : row M d 0 y T = M.pi y := by
  refine tendsto_nhds_unique (row_limit M d 0 T ht y)
    (convergence M d 0 (fun x _ => M.pi x) (fun _ => rfl) ?_ T ht y)
  intro x t
  simpa [feed, jump, exitRate, Finset.sum_mul, ← M.stationary, mul_comm (M.pi x)] using
    (hasDerivAt_const t (M.pi x))

end Dyson
end

noncomputable section
open MeasureTheory Filter TUR
open scoped ENNReal Matrix.Norms.Operator
namespace Dyson
variable {n : ℕ} (M : Network n) (d : Weight n) (T : ℝ) (ht : 0 ≤ T)

theorem integral_layer (z : ℝ) :
    (∫⁻ h, ENNReal.ofReal (Real.exp (z * jumpSum d h)) ∂pathLaw M T) =
      ∑' m, layer M d z T m (fun _ => 1) := by
  have hm : Measurable (fun h => ENNReal.ofReal (Real.exp (z * jumpSum d h))) :=
    (measurable_const.mul (JumpCorrector.measurable_jump d)).exp.ennreal_ofReal
  unfold pathLaw
  rw [lintegral_sum_measure]
  refine tsum_congr fun m => ?_
  have hs : Measurable (Sigma.mk m : History n m → TUR.Path n) :=
    fun _ h => MeasurableSpace.measurableSet_iInf.mp h m
  have hj : Measurable (fun a : History n m => ENNReal.ofReal (Real.exp (z * jumpSum d ⟨m,a⟩))) := hm.comp hs
  rw [lintegral_map hm hs, lintegral_withDensity_eq_lintegral_mul _ (dens_meas M T) hj]
  rw [lintegral_prod _ ((dens_meas M T).mul hj).aemeasurable,
    lintegral_count, tsum_fintype]
  simp only [layer, mul_one]
  rfl

theorem row_sum (z : ℝ) : tiltedMoment M d T z = ∑ y, row M d z y T := Finset.sum_comm

include ht
theorem bridge (z : ℝ) : Integrable (fun h => Real.exp (z * jumpSum d h)) (pathLaw M T) ∧
    mgf M d T z = tiltedMoment M d T z := by
  have he : (∫⁻ h, ENNReal.ofReal (Real.exp (z * jumpSum d h)) ∂pathLaw M T) =
      ENNReal.ofReal (tiltedMoment M d T z) := by
    rw [integral_layer, row_sum]
    refine tendsto_nhds_unique (ENNReal.summable.hasSum.tendsto_sum_nat) ?_
    have hlim := ENNReal.tendsto_ofReal (tendsto_finsetSum Finset.univ
      (fun y _ => row_limit M d z T ht y))
    refine hlim.congr' (Eventually.of_forall fun k => ?_)
    simp only [approx, layer_term M d z _ T ht, mul_one]
    rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun y _ => term_nn M d z i y T ht)]
    simp only [ENNReal.ofReal_sum_of_nonneg (fun y _ => term_nn M d z _ y T ht)]
  have hn : 0 ≤ᵐ[pathLaw M T] (fun h => Real.exp (z * jumpSum d h)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hm : Measurable (fun h => Real.exp (z * jumpSum d h)) :=
    (measurable_const.mul (JumpCorrector.measurable_jump d)).exp
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (by rw [he]; simp)⟩, ?_⟩
  rw [mgf, integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, he, ENNReal.toReal_ofReal]
  rw [row_sum]
  exact Finset.sum_nonneg fun _ _ => row_nn M d z T ht _

theorem moments : IsProbabilityMeasure (pathLaw M T) ∧ MemLp (jumpSum d) 2 (pathLaw M T) :=
  JumpBridge.finite_moments M d T (bridge M d T ht)

end Dyson
end

noncomputable section
open Filter TUR JumpCorrector
open scoped Topology
namespace Spectral
variable {n : ℕ} (M : Network n) (d : Weight n)

abbrev Vec (n : ℕ) := State n → ℝ
abbrev Space (n : ℕ) := ℝ × Vec n
def system (v : Space n) : Space n := (v.1, fun x =>
  (∑ y, M.rate x y * (Real.exp (v.1 * d.val x y + (v.2 y - v.2 x)) - 1)) + v.2 ⟨0,M.nonempty⟩)

theorem smooth : ContDiff ℝ 2 (system M d) := by unfold system; fun_prop
theorem origin : system M d 0 = 0 := by ext <;> simp [system]

theorem regular : Function.Injective (fderiv ℝ (system M d) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hd := ((smooth M d).differentiable (by norm_num) 0).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hz : HasDerivAt (fun t : ℝ => system M d (t • v)) 0 0 := by
    rw [← hv]
    exact (show HasFDerivAt (system M d) (fderiv ℝ (system M d) 0) ((0:ℝ) • v) by simpa).comp_hasDerivAt 0 hline
  have hfst : v.1 = 0 := by
    have hh : HasDerivAt (fun t : ℝ => t * v.1) 0 0 := hz.fst
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.1).unique hh
  refine Prod.ext hfst (pinned_injective M ?_)
  change pinned M v.2 = pinned M 0
  rw [map_zero]
  funext x
  have hx := hasDerivAt_pi.mp hz.snd x
  have hy (y) : HasDerivAt (fun t : ℝ => M.rate x y * (Real.exp
      ((t*v.1)*d.val x y + (t*v.2 y - t*v.2 x)) - 1)) (M.rate x y * (v.2 y - v.2 x)) 0 := by
    have hid := hasDerivAt_id' (0:ℝ)
    simpa [hfst] using (((((hid.mul_const v.1).mul_const (d.val x y)).add
      ((hid.mul_const (v.2 y)).sub (hid.mul_const (v.2 x)))).exp.sub_const 1).const_mul (M.rate x y))
  have he := ((HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hy y)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (v.2 ⟨0,M.nonempty⟩))).unique hx
  simpa [pinned] using he

theorem branch : ∃ p : ℝ → Vec n, p 0 = 0 ∧ ContDiffAt ℝ 2 p 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), system M d (t,p t) = (t,0) := by
  let A := fderiv ℝ (system M d) 0
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨regular M d, LinearMap.surjective_of_injective (regular M d)⟩).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 2 (system M d) 0 := (smooth M d).contDiffAt
  have hd : HasFDerivAt (system M d) (e : Space n →L[ℝ] Space n) 0 :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inv := hc.localInverse hd hn
  have hi : inv 0 = 0 := (congrArg inv (origin M d).symm).trans (hc.localInverse_apply_image hd hn)
  have hs : ContDiffAt ℝ 2 inv 0 := (origin M d) ▸ hc.to_localInverse hd hn
  have he : ∀ᶠ u in 𝓝 (0 : Space n), system M d (inv u) = u := by
    let home := hc.toOpenPartialHomeomorph (system M d) hd hn
    have hm : (0 : Space n) ∈ home.target := (origin M d) ▸ hc.image_mem_toOpenPartialHomeomorph_target hd hn
    exact (home.open_target.eventually_mem hm).mono fun u hu => home.right_inv hu
  let line : ℝ → Space n := fun t => (t,0)
  have hl : ContDiffAt ℝ 2 line 0 := by unfold line; fun_prop
  have hcomp : ContDiffAt ℝ 2 (inv ∘ line) 0 := ContDiffAt.comp 0 (f := line) hs hl
  refine ⟨fun t => (inv (line t)).2, congrArg Prod.snd hi, hcomp.snd, ?_⟩
  have ht : Tendsto line (𝓝 0) (𝓝 0) := hl.continuousAt
  filter_upwards [ht.eventually he] with t ht'
  have hf : (inv (line t)).1 = t := congrArg Prod.fst ht'
  have hp : (t,(inv (line t)).2) = inv (line t) := Prod.ext hf.symm rfl
  exact (congrArg (system M d) hp).trans ht'

end Spectral
end

noncomputable section
open Filter TUR JumpCorrector
open scoped Topology
namespace Spectral

def Jet (f : ℝ → ℝ) (a b : ℝ) := ∃ g : ℝ → ℝ,
  (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t) ∧ g 0 = a ∧ HasDerivAt g b 0

namespace Jet
variable {f g : ℝ → ℝ} {a b c e : ℝ}

theorem first (h : Jet f a b) : HasDerivAt f a 0 := by
  obtain ⟨_,hd,rfl,_⟩ := h
  exact hd.self_of_nhds

theorem second (h : Jet f a b) : HasDerivAt (deriv f) b 0 := by
  obtain ⟨_,hd,_,hs⟩ := h
  exact hs.congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)

theorem smooth (h : ContDiffAt ℝ 2 f 0) : Jet f (deriv f 0) (deriv (deriv f) 0) := by
  refine ⟨deriv f, (h.eventually (by norm_num)).mono fun _ ht =>
    (ht.differentiableAt (by norm_num)).hasDerivAt, rfl, ?_⟩
  exact ((h.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

theorem unique (hf : Jet f a b) (hg : Jet g c e) (he : f =ᶠ[𝓝 0] g) : a = c ∧ b = e :=
  ⟨hf.first.deriv.symm.trans (he.deriv_eq.trans hg.first.deriv),
    hf.second.deriv.symm.trans (he.deriv.deriv_eq.trans hg.second.deriv)⟩

theorem const (v : ℝ) : Jet (fun _ => v) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t v, rfl, hasDerivAt_const _ _⟩

theorem linear (v : ℝ) : Jet (fun t => t*v) v 0 :=
  ⟨fun _ => v, Eventually.of_forall fun t => by simpa using (hasDerivAt_id' t).mul_const v,
    rfl, hasDerivAt_const _ _⟩

theorem add (hf : Jet f a b) (hg : Jet g c e) : Jet (fun t => f t + g t) (a+c) (b+e) := by
  obtain ⟨df,hd,rfl,hs⟩ := hf
  obtain ⟨dg,hd',rfl,hs'⟩ := hg
  exact ⟨fun t => df t + dg t, (hd.and hd').mono fun _ h => h.1.add h.2, rfl, hs.add hs'⟩

theorem sub (hf : Jet f a b) (hg : Jet g c e) : Jet (fun t => f t - g t) (a-c) (b-e) := by
  obtain ⟨df,hd,rfl,hs⟩ := hf
  obtain ⟨dg,hd',rfl,hs'⟩ := hg
  exact ⟨fun t => df t - dg t, (hd.and hd').mono fun _ h => h.1.sub h.2, rfl, hs.sub hs'⟩

theorem scale (hf : Jet f a b) (v : ℝ) : Jet (fun t => v * f t) (v*a) (v*b) := by
  obtain ⟨df,hd,rfl,hs⟩ := hf
  exact ⟨fun t => v * df t, hd.mono fun _ h => h.const_mul v, rfl, hs.const_mul v⟩

theorem mul (hf : Jet f a b) (hg : Jet g c e) : Jet (fun t => f t * g t)
    (a*g 0 + f 0*c) (b*g 0 + a*c + (a*c + f 0*e)) := by
  obtain ⟨df,hd,rfl,hs⟩ := hf
  obtain ⟨dg,hd',rfl,hs'⟩ := hg
  exact ⟨fun t => df t * g t + f t * dg t, (hd.and hd').mono fun _ h => h.1.mul h.2, rfl,
    (hs.mul hd'.self_of_nhds).add (hd.self_of_nhds.mul hs')⟩

theorem exp (hf : Jet f a b) : Jet (fun t => Real.exp (f t))
    (Real.exp (f 0)*a) (Real.exp (f 0)*a*a + Real.exp (f 0)*b) := by
  obtain ⟨df,hd,rfl,hs⟩ := hf
  exact ⟨fun t => Real.exp (f t) * df t, hd.mono fun _ h => h.exp, rfl,
    hd.self_of_nhds.exp.mul hs⟩

theorem sum {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} {v w : ι → ℝ}
    (h : ∀ i, Jet (u i) (v i) (w i)) : Jet (fun t => ∑ i, u i t) (∑ i, v i) (∑ i, w i) := by
  unfold Jet at h
  choose df hd he hs using h
  refine ⟨fun t => ∑ i, df i t, ?_, by simp [he], HasDerivAt.fun_sum fun i _ => hs i⟩
  exact (eventually_all.mpr hd).mono fun t ht => HasDerivAt.fun_sum fun i _ => ht i

end Jet

variable {n : ℕ} (M : Network n) (d : Weight n)

def Eigen (z L : ℝ) (p : Vec n) := ∀ x,
    (∑ y, M.rate x y * (Real.exp (z*d.val x y + (p y - p x)) - 1)) = L

theorem data : ∃ (p : ℝ → Vec n) (L : ℝ → ℝ) (pot acc : Vec n),
    p 0 = 0 ∧ L 0 = 0 ∧ ContDiffAt ℝ 2 L 0 ∧
    (∀ᶠ z in 𝓝 0, Eigen M d z (L z) (p z)) ∧
    (∀ x, Jet (fun z => p z x) (pot x) (acc x)) ∧
    (∀ x, drift M (corrected d pot) x = meanCurrent M d) ∧
    Jet L (meanCurrent M d) (noise M (corrected d pot)) := by
  obtain ⟨p,hp,hc,he⟩ := branch M d
  let L := fun z => -p z ⟨0,M.nonempty⟩
  have hL : ContDiffAt ℝ 2 L 0 := by unfold L; fun_prop
  have eig : ∀ᶠ z in 𝓝 0, Eigen M d z (L z) (p z) := by
    filter_upwards [he] with z hz
    intro x
    exact eq_neg_of_add_eq_zero_left (congrFun (congrArg Prod.snd hz) x)
  let pot := fun x => deriv (fun z => p z x) 0
  let acc := fun x => deriv (deriv (fun z => p z x)) 0
  let w := corrected d pot
  have hj (x) : Jet (fun z => p z x) (pot x) (acc x) := Jet.smooth (by fun_prop)
  have hedge (x y) : Jet (fun z => M.rate x y *
      (Real.exp (z*d.val x y + (p z y - p z x)) - 1)) (M.rate x y * w.val x y)
        (M.rate x y * ((w.val x y)^2 + (acc y - acc x))) := by
    simpa [hp, w, corrected, sq] using ((((Jet.linear (d.val x y)).add
      ((hj y).sub (hj x))).exp.sub (Jet.const 1)).scale (M.rate x y))
  have hrow (x) := (Jet.sum (hedge x)).unique (Jet.smooth hL) (eig.mono fun z hz => hz x)
  have hd (x) : drift M w x = deriv L 0 := (hrow x).1
  have hm := mean_drift M w
  simp only [hd, ← Finset.sum_mul, M.pi_sum, one_mul, w, mean_corrected] at hm
  have hs : deriv (deriv L) 0 = noise M w := by
    calc
      _ = ∑ x, M.pi x * deriv (deriv L) 0 := by rw [← Finset.sum_mul, M.pi_sum, one_mul]
      _ = ∑ x, M.pi x * ∑ y, M.rate x y * ((w.val x y)^2 + (acc y - acc x)) :=
        Finset.sum_congr rfl fun x _ => congrArg (M.pi x * ·) (hrow x).2.symm
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, gradient_sum, add_zero]
        simp only [noise, Finset.mul_sum, mul_assoc]
  refine ⟨p,L,pot,acc,hp,by simp [L,hp],hL,eig,hj,fun x => (hd x).trans hm, ?_⟩
  simpa only [hm,hs] using Jet.smooth hL

end Spectral
end

noncomputable section
open MeasureTheory Filter TUR JumpCorrector Dyson
open scoped Topology Matrix.Norms.Operator
namespace Spectral
variable {n : ℕ} (M : Network n) (d : Weight n)

theorem smooth_row (T : ℝ) (y : State n) : ContDiffAt ℝ 2 (fun z => row M d z y T) 0 := by
  let eqv : Flow n ≃L[ℝ] Matrix (State n) (State n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let funMat : ℝ → Flow n := fun z x v => if x = v then -exitRate M x else jump M d z x v
  have hc : ContDiff ℝ 2 funMat := by
    apply contDiff_pi.mpr; intro x
    apply contDiff_pi.mpr; intro v
    unfold funMat jump; split <;> fun_prop
  have hm : ContDiff ℝ 2 (fun z => T • tilted M d z) :=
    (show ContDiff ℝ 2 (fun _ : ℝ => T) from contDiff_const).smul (eqv.contDiff.comp hc)
  have hex : ContDiffAt ℝ 2 (fun z => NormedSpace.exp (T • tilted M d z)) 0 :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt).comp 0 hm.contDiffAt
  have hf : ContDiffAt ℝ 2 (fun z => eqv.symm (NormedSpace.exp (T • tilted M d z))) 0 :=
    eqv.symm.contDiff.contDiffAt.comp 0 hex
  change ContDiffAt ℝ 2 (fun z => ∑ x, M.pi x * eqv.symm (NormedSpace.exp (T • tilted M d z)) x y) 0
  fun_prop

theorem transfer {z L : ℝ} {p : Vec n} (he : Eigen M d z L p) (T : ℝ) :
    ∑ y, row M d z y T * Real.exp (p y) = Real.exp (T*L) * ∑ y, M.pi y * Real.exp (p y) := by
  let F := fun t => ∑ y, row M d z y t * Real.exp (p y)
  have heq (x) : (∑ y, jump M d z x y * Real.exp (p y)) = (L + exitRate M x) * Real.exp (p x) := by
    rw [← he x, exitRate]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_add_cancel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [jump, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hd (t : ℝ) : HasDerivAt F (F t * L) t := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun y _ =>
      (row_deriv M d z y t).mul_const (Real.exp (p y))) using 1
    simp only [feed, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold F
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, heq]
    ring
  have hz (t : ℝ) : HasDerivAt (fun s => F s * Real.exp (-(s*L))) 0 t := by
    convert (hd t).mul ((hasDerivAt_id' t).mul_const L).neg.exp using 1
    ring
  have hh := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) T 0
  simp only [F, row_init, zero_mul, neg_zero, Real.exp_zero, mul_one, Real.exp_neg,
    ← div_eq_mul_inv] at hh
  exact (div_eq_iff (Real.exp_pos _).ne').mp hh |>.trans (mul_comm _ _)

theorem limit {z L : ℝ} {p : Vec n} (he : Eigen M d z L p) :
    Tendsto (fun T => Real.log (mgf M d T z) / T) atTop (𝓝 L) := by
  let C := ‖p‖
  have bound (f : Vec n) (hn : ∀ x, 0 ≤ f x) :
      Real.exp (-C) * (∑ x, f x) ≤ ∑ x, f x * Real.exp (p x) ∧
      (∑ x, f x * Real.exp (p x)) ≤ Real.exp C * (∑ x, f x) := by
    have hb (x) : -C ≤ p x ∧ p x ≤ C := abs_le.mp (by simpa [C] using norm_le_pi_norm p x)
    simp only [Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro x _
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb x).1) (hn x)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb x).2) (hn x)
  have hp := bound M.pi fun x => (M.pi_pos x).le
  rw [M.pi_sum, mul_one, mul_one] at hp
  have hl (b : ℝ) : Tendsto (fun T : ℝ => L + b/T) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl (-2*C)) (hl (2*C))
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [(bridge M d T ht.le z).2, row_sum]
    have hb := bound (fun x => row M d z x T) (row_nn M d z T ht.le)
    rw [transfer M d he] at hb
    have lo := (mul_le_mul_of_nonneg_left hp.1 (Real.exp_pos (T*L)).le).trans hb.2
    have hi := hb.1.trans (mul_le_mul_of_nonneg_left hp.2 (Real.exp_pos (T*L)).le)
    have hs := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lo) (Real.exp_pos _).le
    have hlo := Real.log_le_log (by positivity) lo
    have hhi := Real.log_le_log (by positivity) hi
    simp only [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp] at hlo hhi
    field_simp
    linarith

end Spectral
end

noncomputable section
open MeasureTheory Filter TUR JumpCorrector Dyson
open scoped Topology
namespace Spectral
variable {n : ℕ} (M : Network n) (d : Weight n)

theorem path_jet (T : ℝ) (ht : 0 ≤ T) : Jet (mgf M d T) (pathMean M d T)
    (pathVariance M d T + (pathMean M d T)^2) := by
  have hp := (moments M d T ht).1
  have hi : 0 ∈ interior (ProbabilityTheory.integrableExpSet (jumpSum d) (pathLaw M T)) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun z => (bridge M d T ht z).1)
  have hj := Jet.smooth (ProbabilityTheory.analyticAt_mgf hi).contDiffAt
  have hs := (ProbabilityTheory.iteratedDeriv_two_cgf hi).symm.trans
    (ProbabilityTheory.iteratedDeriv_two_cgf_eq_integral hi)
  simp only [ProbabilityTheory.deriv_cgf_zero hi, probReal_univ, div_one,
    ProbabilityTheory.mgf_zero, zero_mul, Real.exp_zero, mul_one] at hs
  have h2 := ProbabilityTheory.iteratedDeriv_mgf_zero hi 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  rw [ProbabilityTheory.deriv_mgf_zero hi, h2] at hj
  unfold pathVariance pathMean
  rw [← hs, sub_add_cancel]
  exact hj

theorem identities (T : ℝ) (ht : 0 ≤ T) {p : ℝ → Vec n} {L : ℝ → ℝ} {pot acc : Vec n}
    {mean var : ℝ} (hp : p 0 = 0) (hl : L 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, Eigen M d z (L z) (p z))
    (hj : ∀ x, Jet (fun z => p z x) (pot x) (acc x)) (hL : Jet L mean var) :
    pathMean M d T = T*mean ∧ ((∀ x, pot x = 0) → pathVariance M d T = T*var) := by
  let F := fun z => Real.exp (T * L z)
  have hf : Jet F (T*mean) ((T*mean)^2 + T*var) := by
    simpa [hl,F,sq] using (hL.scale T).exp
  let R := fun x z => M.pi x * F z - row M d z x T
  let V := fun x z => Real.exp (p z x) - 1
  have hr (x) : ∃ a b, Jet (R x) a b :=
    ⟨_,_,(hf.scale (M.pi x)).sub (Jet.smooth (smooth_row M d T x))⟩
  choose a b ha using hr
  have hv (x) : Jet (fun z => R x z * V x z) 0 (a x * pot x + a x * pot x) := by
    simpa [hp,hl,V,R,F,row_zero M d T ht] using (ha x).mul ((hj x).exp.sub (Jet.const 1))
  have hsum := hf.add (Jet.sum hv)
  have hmatch : mgf M d T =ᶠ[𝓝 0] fun z => F z + ∑ x, R x z * V x z := by
    filter_upwards [he] with z hz
    rw [(bridge M d T ht z).2, row_sum]
    have hprod : ∑ x, M.pi x * F z * Real.exp (p z x) =
        ∑ x, row M d z x T * Real.exp (p z x) := by
      rw [transfer M d hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold F; ring
    simp only [R,V,sub_mul,mul_sub,mul_one, Finset.sum_sub_distrib, hprod, ← Finset.sum_mul,
      M.pi_sum,one_mul]
    ring
  obtain ⟨hm,hs⟩ := (path_jet M d T ht).unique hsum hmatch
  simp only [Finset.sum_const_zero, add_zero] at hm
  refine ⟨hm, fun hz => ?_⟩
  simp only [hz,mul_zero,add_zero,Finset.sum_const_zero,hm] at hs
  linarith

theorem shifted (pot : Vec n) {z L : ℝ} {p : Vec n} (he : Eigen M d z L p) :
    Eigen M (corrected d pot) z L (fun x => p x - z * pot x) := by
  intro x
  rw [← he x]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [corrected]
  ring_nf

theorem finite (T : ℝ) (ht : 0 ≤ T) {p : ℝ → Vec n} {L : ℝ → ℝ} {pot acc : Vec n}
    {mean var : ℝ} (hp : p 0 = 0) (hl : L 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, Eigen M d z (L z) (p z))
    (hj : ∀ x, Jet (fun z => p z x) (pot x) (acc x)) (hL : Jet L mean var) :
    pathMean M d T = T*mean ∧ pathVariance M (corrected d pot) T = T*var := by
  have hshift (x) : Jet (fun z => p z x - z * pot x) 0 (acc x) := by
    simpa using (hj x).sub (Jet.linear (pot x))
  exact ⟨(identities M d T ht hp hl he hj hL).1,
    (identities M (corrected d pot) T ht (p := fun z x => p z x - z * pot x)
      (pot := fun _ => 0) (by funext x; simp [hp]) hl (he.mono fun _ hz => shifted M d pot hz)
      hshift hL).2 (fun _ => rfl)⟩

end Spectral
end

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter TUR JumpCorrector Dyson Spectral

theorem tilted_path_bridge {n : ℕ} (M : Network n) (d : Weight n) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T)) ∧
    (∀ T z : ℝ, 0 ≤ T →
      Integrable (fun h => Real.exp (z * jumpSum d h)) (pathLaw M T) ∧
      mgf M d T z = tiltedMoment M d T z) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ Λ : ℝ → ℝ,
      ContDiffOn ℝ 2 Λ (Set.Ioo (-ε) ε) ∧ Λ 0 = 0 ∧
      (∀ z ∈ Set.Ioo (-ε) ε,
        Tendsto (fun T => Real.log (mgf M d T z) / T) atTop (nhds (Λ z))) ∧
      HasDerivAt Λ (meanCurrent M d) 0 ∧
      (∀ T : ℝ, 0 ≤ T → MemLp (jumpSum d) 2 (pathLaw M T)) ∧
      Tendsto (fun T => pathMean M d T / T) atTop (nhds (meanCurrent M d)) ∧
      Tendsto (fun T => pathVariance M d T / T) atTop (nhds (deriv (deriv Λ) 0)) := by
  obtain ⟨p,L,pot,acc,hp,hl,hc,he,hj,_,hL⟩ := Spectral.data M d
  have hf := fun T ht => Spectral.finite M d T ht hp hl he hj hL
  have hv := (variance_limit M d pot (fun T ht =>
    ⟨(moments M (corrected d pot) T ht).1,(moments M (corrected d pot) T ht).2,(hf T ht).2⟩)).2
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp ((hc.eventually (by norm_num)).and he)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  refine ⟨fun T ht => (moments M d T ht).1, fun T z ht => bridge M d T ht z,
    ε,hε,L,fun z hz => (hsub hz).1.contDiffWithinAt,hl,
    fun z hz => Spectral.limit M d (hsub hz).2,hL.first,fun T ht => (moments M d T ht).2,?_,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [(hf T ht.le).1, mul_div_cancel_left₀ _ ht.ne']
  · rw [hL.second.deriv]; exact hv

theorem steady_state_TUR {n : ℕ} (M : Network n) (d : Weight n) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
      MemLp (jumpSum d) 2 (pathLaw M T)) ∧
    ∃ D : ℝ, 0 ≤ D ∧
      Tendsto (fun T => pathVariance M d T / T) atTop (nhds D) ∧
      2 * (meanCurrent M d)^2 ≤ D * entropy M := by
  obtain ⟨p,L,pot,acc,hp,hl,_,he,hj,_,hL⟩ := Spectral.data M d
  obtain ⟨hm,hv⟩ := variance_limit M d pot (fun T ht =>
    ⟨(moments M (corrected d pot) T ht).1,(moments M (corrected d pot) T ht).2,
      (Spectral.finite M d T ht hp hl he hj hL).2⟩)
  refine ⟨hm, noise M (corrected d pot), ?_, hv, ?_⟩
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (M.pi_pos x).le (M.rate_nonneg x y)) (sq_nonneg _)
  · simpa only [mean_corrected] using noise_bound M (corrected d pot)
end
