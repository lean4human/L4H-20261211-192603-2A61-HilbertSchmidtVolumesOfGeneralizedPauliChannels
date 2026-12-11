import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let dimension : ℝ := d
    let lowerBound : ℝ := -1 / (dimension - 1)
    let metricScale : ℝ := Real.sqrt (dimension - 1) / dimension
    let inverseRoot : ℝ := 1 / Real.sqrt (dimension - 1)
    let coordinateSum : {m : ℕ} → (Fin m → ℝ) → ℝ :=
      fun {_} x => Finset.univ.sum x
    let maximalRegion : Set (Fin (d + 1) → ℝ) :=
      {x | lowerBound ≤ coordinateSum x ∧
        ∀ i, coordinateSum x ≤ 1 + dimension * x i}
    (metricScale ^ (d + 1) * (MeasureTheory.volume maximalRegion).toReal =
      dimension / (Nat.factorial (d + 1) : ℝ) * inverseRoot ^ (d + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ d →
      let extraMultiplicity : ℝ := dimension + 1 - (n : ℝ)
      let weightedSum (x : Fin n → ℝ) (t : ℝ) : ℝ :=
        coordinateSum x + extraMultiplicity * t
      let channelRegion : Set ((Fin n → ℝ) × ℝ) :=
        {p | lowerBound ≤ weightedSum p.1 p.2 ∧
          (∀ i, weightedSum p.1 p.2 ≤ 1 + dimension * p.1 i) ∧
          weightedSum p.1 p.2 ≤ 1 + dimension * p.2}
      let zeroSlice : Set (Fin n → ℝ) :=
        {x | (x, (0 : ℝ)) ∈ channelRegion}
      let ratio : ℝ := ((n : ℝ) - 1) / (dimension - 1)
      (Real.sqrt extraMultiplicity * metricScale ^ (n + 1) *
          (MeasureTheory.volume channelRegion).toReal =
        dimension / (Real.sqrt extraMultiplicity * (Nat.factorial (n + 1) : ℝ)) *
          inverseRoot ^ (n + 1)) ∧
      (metricScale ^ n * (MeasureTheory.volume zeroSlice).toReal =
        metricScale ^ n * (dimension / ((dimension - 1) * (Nat.factorial n : ℝ))) *
          Finset.univ.sum (fun j : Fin n => ratio ^ (j : ℕ))))
