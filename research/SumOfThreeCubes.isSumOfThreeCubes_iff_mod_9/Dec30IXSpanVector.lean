import Dec30IXSpanCut

/-! Two small dual vectors give a primal scalar test, including at nonprimitive moduli. -/
namespace ThreeCubesResearch.IX.Span

theorem meet_bound (p q : Q) (b c : ℤ)
    (p0 : |p.x| ≤ b) (p1 : |p.y| ≤ b) (p2 : |p.z| ≤ b)
    (q0 : |q.x| ≤ c) (q1 : |q.y| ≤ c) (q2 : |q.z| ≤ c) :
    |(meet p q).x| ≤ 2*b*c ∧ |(meet p q).y| ≤ 2*b*c ∧ |(meet p q).z| ≤ 2*b*c := by
  have bound {s t u v : ℤ} (hs : |s| ≤ b) (ht : |t| ≤ c)
      (hu : |u| ≤ b) (hv : |v| ≤ c) : |s*t-u*v| ≤ 2*b*c := by
    have hb : 0 ≤ b := (abs_nonneg _).trans hs
    calc
      _ ≤ |s*t| + |u*v| := abs_sub _ _
      _ ≤ b*c + b*c := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hs ht (abs_nonneg _) hb)
          (mul_le_mul hu hv (abs_nonneg _) hb)
      _ = _ := by ring
  exact ⟨bound p2 q1 p1 q2,bound p0 q2 p2 q0,bound p0 q1 p1 q0⟩

theorem meet_lift {p q : Q} {m r s : ℤ}
    (hp : m ∣ plane p ⟨1,r,s⟩) (hq : m ∣ plane q ⟨1,r,s⟩) :
    m ∣ (meet p q).y - r*(meet p q).x ∧ m ∣ (meet p q).z - s*(meet p q).x := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  simp only [plane,meet] at hu hv ⊢
  constructor
  · refine ⟨q.z*u-p.z*v,?_⟩
    linear_combination q.z*hu-p.z*hv
  · refine ⟨q.y*u-p.y*v,?_⟩
    linear_combination q.y*hu-p.y*hv

theorem first_ne {p q : Q} {m r s : ℤ}
    (hp : m ∣ plane p ⟨1,r,s⟩) (hq : m ∣ plane q ⟨1,r,s⟩)
    (small₁ : |(meet p q).y| < m) (small₂ : |(meet p q).z| < m)
    (sep : meet p q ≠ ⟨0,0,0⟩) : (meet p q).x ≠ 0 := by
  intro hx
  obtain ⟨hy,hz⟩ := meet_lift hp hq
  simp only [hx,mul_zero,sub_zero] at hy hz
  have cut {x : ℤ} (u : m ∣ x) (v : |x| < m) : x = 0 := by
    by_contra h
    have hh : m ∣ |x| := by
      rcases le_total 0 x with r|r
      · rwa [abs_of_nonneg r]
      · rwa [abs_of_nonpos r,dvd_neg]
    exact (not_lt.mpr (Int.le_of_dvd (abs_pos.mpr h) hh)) v
  exact sep (Q.ext' hx (cut hy small₁) (cut hz small₂))

theorem small_plane {p q : Q} {m r s b c : ℤ}
    (hp : m ∣ plane p ⟨1,r,s⟩) (hq : m ∣ plane q ⟨1,r,s⟩)
    (p0 : |p.x| ≤ b) (p1 : |p.y| ≤ b) (p2 : |p.z| ≤ b)
    (q0 : |q.x| ≤ c) (q1 : |q.y| ≤ c) (q2 : |q.z| ≤ c)
    (small : 2*b*c < m)
    (reject : ∀ x y k : ℤ, x ≠ 0 → m ∣ y-r*x → m ∣ k-s*x →
      |x| ≤ 2*b*c → |y| ≤ 2*b*c → |k| ≤ 2*b*c → False) :
    meet p q = ⟨0,0,0⟩ := by
  by_contra h
  obtain ⟨hx,hy,hz⟩ := meet_bound p q b c p0 p1 p2 q0 q1 q2
  obtain ⟨h1,h2⟩ := meet_lift hp hq
  exact reject _ _ _ (first_ne hp hq (hy.trans_lt small) (hz.trans_lt small) h)
    h1 h2 hx hy hz

#print axioms meet_bound
#print axioms meet_lift
#print axioms first_ne
#print axioms small_plane

end ThreeCubesResearch.IX.Span
