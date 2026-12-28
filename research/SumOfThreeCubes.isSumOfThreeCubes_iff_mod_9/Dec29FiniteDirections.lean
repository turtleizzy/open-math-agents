import Dec29FiniteLine
import Dec29FinitePlane

/-! Three scales of small integral directions, applied to two checkpoints. -/
namespace ThreeCubesResearch.FiniteLift

/-- Directions orthogonal to the coordinate squares to precision m. -/
structure Short (B m : ℤ) (p a : Tri) : Prop where
  size : Box B 2 a
  tan : m ∣ dot a (grad p)

def Reached (B m : ℤ) (p u w : Tri) : Prop :=
  (∀ h : Tri, (∀ a : Tri, Short B m p a → dot h a=0) → dot h w=dot h u) ∧
  (∀ v : Tri, (∀ a : Tri, Short B m p a → cross v a=O) → Along v u w)

variable {h u w p v a b q r : Tri} {n B m D E s : ℤ}

theorem orthogonal (nc : Noncube n) (hn : Small B 1 n) (a0 : Short B (B^12) p a)
    (bh : Box B 5 h) (d : B^12 ∣ m) (rho : Radial m n s h p) : dot h a=0 := by
  have l : s*dot a (grad p) ≡ n*dot h a [ZMOD B^12] := by
    have v := Near.dot (Near.drop rho d) a
    rw [show dot a (sc s (grad p))=s*dot a (grad p) by unfold sc dot; ring,
        show dot a (sc n h)=n*dot h a by unfold sc dot; ring] at v
    exact v
  have z := l.dvd_iff.mp (dvd_mul_of_dvd_right a0.tan _)
  exact (mul_eq_zero.mp ((hn.mul (bh.dot a0.size)).vanish (by decide) z)).resolve_left nc.ne

theorem short_plane (nc : Noncube n) (hn : Small B 1 n) (lo : B^5 ≤ D)
    (f : B^12 ∣ D^512) (e : Scene D n u w p)
    (rw0 : Reached B (B^12) p u w) (rp : Reached B (B^12) p u p)
    (ha : Short B (D^512) p a) (hb : Short B (D^512) p b)
    (ab : cross a b ≠ O) : F w=n := by
  have r := from_two ha.tan hb.tan e.goal
  have t := ha.size.cross hb.size
  have z := fun c (hc : Short B (B^12) p c) => orthogonal nc hn hc t f r
  have g {x : ℤ} (s : Small B 5 x) : Small D 1 x :=
    ⟨e.target.ten,by rw [pow_one]; exact s.le.trans lo⟩
  exact plane nc e ⟨g t.x,g t.y,g t.z⟩ ab (rw0.1 _ z) (rp.1 _ z) r

theorem either_point (nc : Noncube n) (hn : Small B 1 n)
    (lo : B^5 ≤ D) (hi : B^2 ≤ E) (f : B^12 ∣ D^512) (f' : D^512 ∣ E^512)
    (e : Scene D n u w p) (e' : Scene E n q r p)
    (w0 : Reached B (B^12) p u w) (p0 : Reached B (B^12) p u p)
    (w1 : Reached B (D^512) p q r) (p1 : Reached B (D^512) p q p)
    (hv : Short B (E^512) p v) (nv : v ≠ O) : F w=n ∨ F r=n := by
  have mid : Short B (D^512) p v := ⟨hv.size,f'.trans hv.tan⟩
  by_cases h : ∀ a : Tri, Short B (D^512) p a → cross v a=O
  · have g {x : ℤ} (s : Small B 2 x) : Small E 1 x :=
      ⟨e'.target.ten,by rw [pow_one]; exact s.le.trans hi⟩
    have z : Box E 1 v := ⟨g hv.size.x,g hv.size.y,g hv.size.z⟩
    exact Or.inr (line e' z nv (w1.2 _ h) (p1.2 _ h) hv.tan)
  push Not at h
  obtain ⟨b,hb,ne⟩ := h
  exact Or.inl (short_plane nc hn lo f e w0 p0 mid hb ne)

#print axioms either_point

end ThreeCubesResearch.FiniteLift
