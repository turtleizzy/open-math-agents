import Dec26DyadicObstruction

/-! An infinite family of hard targets with a forced denominator on the marked
slice, and an integral triple on the coordinate exactly twelve below it. -/

namespace ThreeCubesResearch.DyadicPellReturn
open NormAtTwo

def step (q : ℤ × ℤ) : ℤ × ℤ :=
  (243+55*q.1-72*q.2,-177-42*q.1+55*q.2)

def seq : ℕ → ℤ × ℤ
  | 0 => (-1,5)
  | i+1 => step (seq i)

theorem invariant (a z : ℤ) :
    let r := step (a,z)
    r.1^3+(7-r.1)^3+(r.2-12)^3-r.2^3 = a^3+(7-a)^3+(z-12)^3-z^3 := by
  dsimp [step]
  ring

theorem orbit (i : ℕ) :
    let a := (seq i).1
    let z := (seq i).2
    a ≤ -1 ∧ 5+135*(i:ℤ) ≤ z ∧ z%3=2 ∧
    a^3+(7-a)^3+(z-12)^3-z^3=43 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨ha,hz,h3,he⟩ := ih
    change (step (seq i)).1 ≤ -1 ∧ 5+135*((i+1:ℕ):ℤ) ≤ (step (seq i)).2 ∧
      (step (seq i)).2%3=2 ∧ _
    refine ⟨?_,?_,?_,(invariant _ _).trans he⟩ <;> dsimp [step] <;> omega

theorem returns (B : ℤ) :
    ∃ n z a : ℤ, B<n ∧ B<z ∧ n%9=6 ∧
    (7/2:ℚ)^3+(1/2:ℚ)^3+(z:ℚ)^3=n ∧
    (∀ x y : ℚ, x^3+y^3+(z:ℚ)^3=n → 2∣x.den ∧ 2∣y.den) ∧
    a^3+(7-a)^3+(z-12)^3=n := by
  let i := B.toNat
  let z := (seq i).2
  obtain ⟨_,hz,h3,he⟩ := orbit i
  have hb : B < z := by unfold z i at *;omega
  have hp : 1 ≤ z := by unfold z; omega
  have hc : z^3%9=8 := by
    have hm := DyadicNorm.cubic z
    change z%3=2 at h3
    omega
  refine ⟨43+z^3,z,(seq i).1,?_,hb,by omega,?_,?_,?_⟩
  · have : z≤z^3 := le_self_pow₀ hp (by decide)
    omega
  · push_cast;ring
  · intro x y h
    push_cast at h
    apply forced_halves 1 (by decide)
    norm_num [NormAtTwo.residual]
    linarith
  · change (seq i).1^3+(7-(seq i).1)^3+(z-12)^3-z^3=43 at he
    linarith

end ThreeCubesResearch.DyadicPellReturn
