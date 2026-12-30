import Dec30QCDrawFrame

/-! Composite Hensel lifting when the derivative only supplies a fixed divisor. -/
namespace ThreeCubesResearch.QC

namespace Draw

def Supply (M B a : ℤ) : Prop := ∃ r s : ℤ, r*a + s*(B*M) = B

variable {M B a b x : ℤ}

theorem Supply.move (h : Supply M B a) (e : a ≡ b [ZMOD B*M]) : Supply M B b := by
  obtain ⟨r,s,z⟩ := h
  obtain ⟨u,t⟩ := e.dvd
  exact ⟨r,s-r*u,by linear_combination z + r*t⟩

theorem Supply.coprime (h : IsCoprime a (B*M)) : Supply M B a := by
  obtain ⟨r,s,t⟩ := h
  exact ⟨B*r,B*s,by linear_combination B*t⟩

theorem Supply.left (h : Supply M B a) (e : IsCoprime b (B*M)) :
    Supply M B (a*b) := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨u,v,z⟩ := e
  exact ⟨r*u,s+r*a*v,by linear_combination t+r*a*z⟩

theorem hensel (f g : ℤ → ℤ)
    (taylor : ∀ y t, ∃ h : ℤ, f (y+t) = f y + t*g y + t^2*h)
    (respect : ∀ y, x ≡ y [ZMOD B*M] → g x ≡ g y [ZMOD B*M])
    (d : Supply M B (g x)) (hit : B^2*M ∣ f x) (k : ℕ) :
    ∃ y, x ≡ y [ZMOD B*M] ∧ M^k ∣ f y := by
  suffices ∃ y, x ≡ y [ZMOD B*M] ∧ B^2*M^(k+1) ∣ f y by
    obtain ⟨y,u,v⟩ := this
    exact ⟨y,u,dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : k ≤ k+1)) _) v⟩
  induction k with
  | zero => exact ⟨x,Int.ModEq.refl _,by simpa using hit⟩
  | succ k ih =>
    obtain ⟨y,e,v,t⟩ := ih
    obtain ⟨r,s,w⟩ := d.move (respect _ e)
    let z := -(B*M^(k+1)*r*v)
    obtain ⟨h,H⟩ := taylor y z
    refine ⟨y+z,e.trans (Int.modEq_iff_dvd.mpr ⟨-M^k*r*v,?_⟩),
      s*v+M^k*r^2*v^2*h,?_⟩
    · unfold z; ring
    unfold z at H ⊢
    linear_combination H + t - B*M^(k+1)*v*w

theorem square {u c : ℤ} (d : Supply M B (2*c^2*u))
    (hit : c^2*u^2 ≡ a [ZMOD B^2*M]) (k : ℕ) :
    ∃ y, u ≡ y [ZMOD B*M] ∧ c^2*y^2 ≡ a [ZMOD M^k] := by
  obtain ⟨y,e,h⟩ := hensel (fun t => c^2*t^2-a) (fun t => 2*c^2*t)
    (fun s t => ⟨c^2,by ring⟩) (fun _ i => i.mul_left _) d hit.symm.dvd k
  exact ⟨y,e,(Int.modEq_iff_dvd.mpr h).symm⟩

theorem scale {u n : ℤ} (d : Supply M B (3*n*u^2))
    (hit : n*u^3 ≡ a [ZMOD B^2*M]) (k : ℕ) :
    ∃ y, u ≡ y [ZMOD B*M] ∧ n*y^3 ≡ a [ZMOD M^k] := by
  obtain ⟨y,e,h⟩ := hensel (fun t => n*t^3-a) (fun t => 3*n*t^2)
    (fun s t => ⟨n*(3*s+t),by ring⟩) (fun _ i => (i.pow 2).mul_left _) d hit.symm.dvd k
  exact ⟨y,e,(Int.modEq_iff_dvd.mpr h).symm⟩

#print axioms square
#print axioms scale

end Draw

end ThreeCubesResearch.QC
