import Dec30VTWeak

/-! Arbitrarily many denominators supported on a fixed finite set of primes. -/
namespace ThreeCubesResearch.VT.Ban

open Filter Topology Bridge.Reflect NX.Toric

set_option maxHeartbeats 2200000

inductive Ray (d a b c : ℤ) : ℤ → ℤ → ℤ → Prop
  | start : Ray d a b c a b c
  | integral {x y z i j k} : Ray d a b c x y z → Path x y z i j k → Ray d a b c i j k
  | divide {x y z q} {s : ℕ} : Ray d a b c (q*x) (q*y) (q*z) → q∣d^s → Ray d a b c x y z

variable {d a b c i j k n x y z q D p : ℤ} {s : ℕ}

theorem Ray.fraction (h : Ray d a b c x y z) (u : q∣d^s)
    (e : x∣q*i) (f : y∣q*j) (g : z∣q*k) : Ray d a b c i j k :=
  (h.integral (Path.start.multiply e f g)).divide u

theorem Ray.keep (v : Ray d a b c i j k) (t : Prime p) (l : ¬p∣d)
    (u : Pair p a b c) : Pair p i j k := by
  induction v with
  | start => exact u
  | integral _ e ih => exact e.keep ih t
  | @divide x y z q s _ e ih =>
    have g : ¬p∣q := fun j => l (t.dvd_of_dvd_pow (j.trans e))
    have r {x : ℤ} (f : p∣q*x) : p∣x := (t.dvd_or_dvd f).resolve_left g
    rcases ih with i|i|i
    · exact .inl ⟨r i.1,r i.2⟩
    · exact .inr (.inl ⟨r i.1,r i.2⟩)
    exact .inr (.inr ⟨r i.1,r i.2⟩)

theorem Ray.weak (v : Ray d a b c (x^3) (y^3) (z^3)) (e : x^3+y^3+z^3=n) :
    Weak d n a b c := by
  intro p i j u
  exact local_cube (v.keep (Nat.prime_iff_prime_int.mp i) j u) i Path.start e

theorem Ray.ratio (v : Ray d a b c i j k) (w : Row n i j k D)
    (r : D≠0) (g : Primitive i j k) (l : Trivial i j) : Weak d n a b c := by
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := w.ratio r g l
  exact v.weak w.level

theorem Weak.neg (h : Weak d (-n) a b c) : Weak d n a b c := by
  intro p i j u
  obtain ⟨y,e⟩ := h p i j u
  exact ⟨-y,by rw [show (-y)^3= -(y^3) by ring,e,Int.cast_neg,neg_neg]⟩

def ViaRay (d : ℤ) (n : ℕ) :=
  ∃ a b c x y z : ℤ, Origin n a b c ∧ Ray d a b c (x^3) (y^3) (z^3) ∧
    (x^3+y^3+z^3=n ∨ x^3+y^3+z^3= -(n:ℤ))

theorem ray_zero (u : d≠0) : Tendsto (freq (ViaRay d)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (weak_zero u) (freq_nonneg _) (freq_mono ?_)
  rintro n ⟨a,b,c,x,y,z,h,v,e⟩
  exact ⟨a,b,c,h,e.elim v.weak (fun j => (v.weak j).neg)⟩

theorem ray_cubed_zero (u : d≠0) : Tendsto (freq (Scale (ViaRay d) 3)) atTop (𝓝 0) :=
  scale_zero (ray_zero u) (by decide)

#print axioms Ray.fraction
#print axioms Ray.ratio
#print axioms ray_zero
#print axioms ray_cubed_zero

end ThreeCubesResearch.VT.Ban
