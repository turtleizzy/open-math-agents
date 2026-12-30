import Dec30VTPart

/-! An explicit finite list of rational cube classes for every primitive row of small minimum gcd. -/
namespace ThreeCubesResearch.VT.Menu

open Finset NX.Toric

set_option maxHeartbeats 2000000

variable {n a b c d x : ℤ} {G : ℕ}

def divs (a : ℤ) := (a.natAbs.divisors.image (fun m : ℕ => (m:ℤ))) ∪
  (a.natAbs.divisors.image (fun m : ℕ => -(m:ℤ)))

theorem member (p : a≠0) (q : x∣a) : x∈divs a := by
  have k : x.natAbs ∈ a.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr q,(Int.natAbs_pos.mpr p).ne'⟩
  apply mem_union.mpr
  rcases le_total 0 x with h|h
  · exact Or.inl (mem_image.mpr ⟨_,k,by rw [Int.natCast_natAbs,abs_of_nonneg h]⟩)
  exact Or.inr (mem_image.mpr ⟨_,k,by rw [Int.natCast_natAbs,abs_of_nonpos h,neg_neg]⟩)

def options (c k : ℤ) := (divs (k^2*c)).image (fun r => k^2*c*r)

def entries (n c : ℤ) := (divs (n-c)).biUnion (options c)

def atGcd (n : ℤ) (g : ℕ) := (divs ((g:ℤ)^3)).biUnion (entries n)

def candidates (n : ℤ) (G : ℕ) := (Icc 1 G).biUnion (atGcd n)

def fee (n : ℤ) (G : ℕ) :=
  ∑ g∈Icc 1 G, ∑ c∈divs ((g:ℤ)^3), ∑ k∈divs (n-c), (divs (k^2*c)).card

theorem price (n : ℤ) (G : ℕ) : (candidates n G).card ≤ fee n G := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro g _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro c _
  apply card_biUnion_le.trans
  exact sum_le_sum fun _ _ => card_image_le

theorem record (p : Row n a b c d) (dn : d≠0) (ne : c≠n) (l : Int.gcd d c≤G) :
    ∃ m∈candidates n G, ∃ w : ℤ, w≠0 ∧ (a*b^2)*m=w^3 := by
  obtain ⟨k,r,w,t,kn,q,y,z⟩ := part p dn
  let g := Int.gcd d c
  have cn := (p.nz dn).2.2
  have gc : 0<g := by
    by_contra! h
    have s : (g:ℤ)∣c := Int.gcd_dvd_right _ _
    rw [show g=0 by omega,Nat.cast_zero,zero_dvd_iff] at s
    exact cn s
  have cf : c∣d^3 := p.cube ▸ dvd_mul_left _ _
  refine ⟨k^2*c*r,mem_biUnion.mpr ⟨g,mem_Icc.mpr ⟨gc,l⟩,?_⟩,w,y,z⟩
  apply mem_biUnion.mpr
  refine ⟨c,member (by positivity) (gcd_cube cf),mem_biUnion.mpr
    ⟨k,member (sub_ne_zero.mpr ne.symm) t,?_⟩⟩
  exact mem_image.mpr ⟨r,member (by positivity) q,rfl⟩

def Cheap (G : ℕ) (a b c d : ℤ) :=
  Int.gcd d a≤G ∨ Int.gcd d b≤G ∨ Int.gcd d c≤G

theorem low (p : Primitive a b c) (dn : d≠0) (z : d.natAbs^2≤G^3) :
    Cheap G a b c d := by
  have q := product p (Int.gcd_dvd_right d a) (Int.gcd_dvd_left d a)
    (Int.gcd_dvd_right d b) (Int.gcd_dvd_left d b)
    (Int.gcd_dvd_right d c) (Int.gcd_dvd_left d c)
  have t := Nat.le_of_dvd (Int.natAbs_pos.mpr (pow_ne_zero 2 dn)) (Int.natAbs_dvd_natAbs.mpr q)
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    Int.natAbs_natCast] at t
  unfold Cheap
  by_contra! r
  have f : G^3 < Int.gcd d a*Int.gcd d b*Int.gcd d c := by
    rw [show G^3=G*G*G by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt r.1 r.2.1) r.2.2
  exact f.not_ge (t.trans z)

#print axioms price
#print axioms record
#print axioms low

end ThreeCubesResearch.VT.Menu
