import Solution
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter TUR

/-- R1, 8 points: stationary law, currents and dissipation of a genuine driven
cycle, with uniqueness among all normalized nonnegative laws. -/
example (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∃! p : State 3 → ℝ, Density p ∧ IsStationary (cycleRate r s) p) ∧
    Density (fun _ : State 3 => (1:ℝ)/3) ∧
    IsStationary (cycleRate r s) (fun _ => (1:ℝ)/3) ∧
    (∀ x y : State 3, (x.val+1)%3 = y.val →
      (1:ℝ)/3 * cycleRate r s x y - (1:ℝ)/3 * cycleRate r s y x = (r-s)/3) ∧
    cycleEntropy r s (fun _ => (1:ℝ)/3) = (r-s) * Real.log (r/s) := cycle_calibration r s hr hs

/-- R2, 12 points: global scalar inequality, including the continuous jbar=0
coefficient, and the physical force identity for positive forward/backward flux. -/
example :
    (∀ j jbar a : ℝ, 0 < a → psi j jbar a ≤ parabola j jbar a) ∧
    (∀ f b : ℝ, 0 < f → 0 < b →
      2 * Real.arsinh ((f-b)/(2*Real.sqrt (f*b))) = Real.log (f/b)) := edge_parabola

/-- R3, 15 points: the stationary scaled trial is admissible and has the bound;
zero-current edges are included without dividing by stationary current. -/
example {n : ℕ} (M : Network n) (c : ℝ) :
    Conservative M (fun x y => c * current M x y) ∧
    jointRate M (M.pi, fun x y => c * current M x y) ≤
      ENNReal.ofReal ((c-1)^2 * entropy M / 4) := stationary_trial M c

#print axioms cycle_calibration
#print axioms edge_parabola
#print axioms stationary_trial
#print axioms contracted_parabola

example {n : ℕ} (M : Network n) (d : Weight n) :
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
      Tendsto (fun T => pathVariance M d T / T) atTop (nhds (deriv (deriv Λ) 0)) := tilted_path_bridge M d
#print axioms tilted_path_bridge

example {n : ℕ} (M : Network n) (d : Weight n) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T) ∧
      MemLp (jumpSum d) 2 (pathLaw M T)) ∧
    ∃ D : ℝ, 0 ≤ D ∧
      Tendsto (fun T => pathVariance M d T / T) atTop (nhds D) ∧
      2 * (meanCurrent M d)^2 ≤ D * entropy M := steady_state_TUR M d
#print axioms steady_state_TUR
#print axioms Dyson.bridge
#print axioms Dyson.moments
#print axioms JumpCorrector.tur_of_constant_drift_moments
#print axioms Spectral.finite
#print axioms Spectral.data
