import Mathlib

/-! Reduction of an integer polynomial to a linear expression at any modular quadratic root. -/
namespace ThreeCubesResearch.QuadLift

/-- Pointwise formal reduction modulo the relation t²=δ, together with stability of congruences. -/
structure Integral (δ : ℤ) (f : ℤ → ℤ) : Prop where
  linear : ∃ a b : ℤ, ∀ t : ℤ, f t ≡ a+t*b [ZMOD t^2-δ]
  stable : ∀ {m t u : ℤ}, t≡u [ZMOD m] → f t≡f u [ZMOD m]

variable {δ : ℤ} {f g : ℤ → ℤ}

theorem Integral.const (z : ℤ) : Integral δ (fun _ => z) :=
  ⟨⟨z,0,by simp⟩,fun _ => Int.ModEq.refl _⟩

theorem Integral.var : Integral δ (fun t => t) :=
  ⟨⟨0,1,by simp⟩,fun e => e⟩

theorem Integral.add (p : Integral δ f) (q : Integral δ g) :
    Integral δ (fun t => f t+g t) := by
  obtain ⟨a,b,h⟩ := p.linear
  obtain ⟨c,d,k⟩ := q.linear
  refine ⟨⟨a+c,b+d,?_⟩,fun e => (p.stable e).add (q.stable e)⟩
  intro t
  rw [show a+c+t*(b+d)=a+t*b+(c+t*d) by ring]
  exact (h t).add (k t)

theorem Integral.sub (p : Integral δ f) (q : Integral δ g) :
    Integral δ (fun t => f t-g t) := by
  obtain ⟨a,b,h⟩ := p.linear
  obtain ⟨c,d,k⟩ := q.linear
  refine ⟨⟨a-c,b-d,?_⟩,fun e => (p.stable e).sub (q.stable e)⟩
  intro t
  rw [show a-c+t*(b-d)=a+t*b-(c+t*d) by ring]
  exact (h t).sub (k t)

theorem Integral.mul (p : Integral δ f) (q : Integral δ g) :
    Integral δ (fun t => f t*g t) := by
  obtain ⟨a,b,h⟩ := p.linear
  obtain ⟨c,d,k⟩ := q.linear
  refine ⟨⟨a*c+δ*b*d,a*d+b*c,?_⟩,fun e => (p.stable e).mul (q.stable e)⟩
  intro t
  refine ((h t).mul (k t)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨-b*d,by ring⟩

theorem Integral.pow (p : Integral δ f) (k : ℕ) : Integral δ (fun t => f t^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Integral.const (δ:=δ) 1)
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul p

theorem Integral.specialize {a b t m : ℤ}
    (h : f t ≡ a+t*b [ZMOD t^2-δ]) (d : m ∣ t^2-δ) :
    f t ≡ a+t*b [ZMOD m] := Int.modEq_iff_dvd.mpr (d.trans h.dvd)

#print axioms Integral.mul
#print axioms Integral.pow
#print axioms Integral.specialize

end ThreeCubesResearch.QuadLift
