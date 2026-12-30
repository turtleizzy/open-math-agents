import Dec30AxesPrimes

/-! A fixed multiplier for the first coordinate at all sufficiently large sites. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X Y h P : ℕ} {x y : ℤ}

theorem vertical (f : Fixed n D A E T) (xp : 0< X) (yp : 0< Y)
    (l : Y∣X) (k : ¬Plane A T E b Y 0 1) :
    ¬(↑(Y^(depth b):ℕ):ℤ)∣slope A (atPower T E b X) 1 := by
  intro a
  apply k
  apply Lattice.lower (X:=atPower T E b Y) (Y:=atPower T E b X)
    (q:=Y^(depth b)) _ (dvd_refl _) (at_common f yp xp l)
  simpa [Switch.Lattice] using a

structure Den (A W : Vec) (B P : ℕ) : Prop where
  ref : ∃ v : ℤ, (B:ℤ)∣(P:ℤ)-v*slope A W 1
  avoid : ∀ x y : ℤ, IsCoprime x y → Lattice A W B x y → ¬(P:ℤ)∣x

theorem avoid_div {K : ℕ} (s : K∣B) (t : K∣P) (w : ¬(K:ℤ)∣slope A W 1)
    (x y : ℤ) (c : IsCoprime x y) (a : Lattice A W B x y) : ¬(P:ℤ)∣x := by
  intro r
  have d := (Int.natCast_dvd_natCast.mpr t).trans r
  have g := c.of_isCoprime_of_dvd_left d
  have z := (Int.natCast_dvd_natCast.mpr s).trans a
  have u := dvd_sub (dvd_mul_of_dvd_left d (slope A W 2)) z
  exact w (g.dvd_of_dvd_mul_left (by simpa using u))

theorem ref_of_gcd {a : ℤ} (hd : Int.gcd (B:ℤ) a∣P) : ∃ v : ℤ, (B:ℤ)∣(P:ℤ)-v*a := by
  obtain ⟨k,i⟩ := Int.natCast_dvd_natCast.mpr hd
  have w := Int.gcd_eq_gcd_ab (B:ℤ) a
  refine ⟨k*Int.gcdB (B:ℤ) a,k*Int.gcdA (B:ℤ) a,?_⟩
  linear_combination i+k*w

theorem common_ref (w : Twin D A E p ℓ) (s : Smooth p ℓ B)
    (pl : p^h∣B → ¬(↑(p^h:ℕ):ℤ)∣slope A W 1)
    (ql : ℓ^h∣B → ¬(↑(ℓ^h:ℕ):ℤ)∣slope A W 1) :
    ∃ v : ℤ, (B:ℤ)∣(↑(p^h*ℓ^h:ℕ):ℤ)-v*slope A W 1 := by
  apply ref_of_gcd
  have d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (B:ℤ) (slope A W 1))
  have e := Int.gcd_dvd_right (B:ℤ) (slope A W 1)
  rcases choose_side (i:=h) (j:=h) (piece w.left.prime w.right.prime s d) with r|r|r
  · exact (pl (r.trans d) ((Int.natCast_dvd_natCast.mpr r).trans e)).elim
  · exact (ql (r.trans d) ((Int.natCast_dvd_natCast.mpr r).trans e)).elim
  · exact r

#print axioms vertical
#print axioms common_ref

end ThreeCubesResearch.Axes
