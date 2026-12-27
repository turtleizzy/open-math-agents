import Dec27TriMove

/-! At a single fixed pair of bounded multipliers we can enforce scale one
or exact balance, keeping the same first two factors and matching every
coefficient modulo the chosen modulus. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid SumOfThreeCubes

variable {n a b x y z s d m L : ℤ} {A B C : Vec ℤ}

def Compatible (n a b m s x y z : ℤ) (A B C : Vec ℤ) :=
  ∃ r : ℤ, ∀ j : ℤ, ∃ w F,
    let S := r+3*x*y*m*j
    Lift n a b S 1 x y w A B F ∧ S ≡ s [ZMOD m] ∧ w ≡ z [ZMOD m] ∧
      congruent m F C ∧ 3*(a*b)^2*m ∣ defect n a b A B F

theorem match_scale (h : Lift n a b s d x y z A B C)
    (hxy : x*y≠0) (cp : IsCoprime d (3*x*y)) (hd : d ≡ 1 [ZMOD m])
    (e : x+y+z=2*s) : Compatible n a b m s x y z A B C := by
  obtain ⟨u,v,f⟩ := cp
  obtain ⟨q,hq⟩ := hd.dvd
  let t := 1+m*q*u
  let l := q*v
  have ht : t ≡ 1 [ZMOD m] :=
    Int.modEq_iff_dvd.mpr ⟨-q*u,by unfold t; ring⟩
  have endpt : t*d+3*x*y*m*l=1 := by
    unfold t l
    linear_combination m*q*f-hq
  refine ⟨t*s,fun j => ?_⟩
  obtain ⟨h1,h2,h3⟩ := residues ht n s d x y z j l A B C
  have hm := h.move hxy m t j l
  rw [endpt] at hm
  refine ⟨_,_,hm,h1,h2,h3,?_⟩
  rw [hm.gap]
  apply mul_dvd_mul_left
  exact Int.modEq_iff_dvd.mp (((h1.mul_left 2).trans
    (by rw [e] : 2*s ≡ x+y+z [ZMOD m])).trans (h2.symm.add_left (x+y)))

def Matched (n a b m L : ℤ) :=
  ∃ (D : ℕ) (s x y z : ℤ) (A B C : Vec ℤ),
    L < D ∧ 1 < D ∧ Squarefree D ∧ (D:ℤ) ≡ 1 [ZMOD m] ∧
    (∀ p : ℕ, p.Prime → p ∣ D → L < p ∧ ¬(p:ℤ) ∣ n) ∧
    IsCoprime (D:ℤ) ((s-x)*(s-y)*(s-z)) ∧ IsCoprime (D:ℤ) s ∧
    IsCoprime (D:ℤ) (3*x*y*z) ∧
    x*y≠0 ∧ Lift n a b s D x y z A B C ∧ x+y+z=2*s ∧ System n a b D A B C ∧
    Compatible n a b m s x y z A B C

theorem matched (hn : ReciprocalPlane.Noncube n)
    (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ a b, Allowed n a ∧ Allowed n b ∧
      ∀ m L : ℤ, m≠0 → 0<L → Matched n a b m L := by
  obtain ⟨a,b,ha,hb,H⟩ := fixed_scale hn ha
  refine ⟨a,b,ha,hb,fun m L hm hL => ?_⟩
  obtain ⟨D,s,x,y,z,A,B,C,big,one,sq,modu,p,cp,cs,c,h,e⟩ := H m L hm hL
  have nz : x*y≠0 := by
    intro hx
    have hd : (D:ℤ)≠0 := by omega
    exact hd (hn.homogeneous (y:=s) (by linear_combination h.row-3*z*hx))
  exact ⟨D,s,x,y,z,A,B,C,big,one,sq,modu,p,cp,cs,c,nz,h,e,h.exact e,
    match_scale h nz c.of_mul_right_left modu e⟩

theorem short_defect (h : Lift n a b s 1 x y z A B C)
    (e : 3*(a*b)^2*m ∣ defect n a b A B C)
    (hsmall : |defect n a b A B C| < |3*(a*b)^2*m|) :
    IsSumOfThreeCubes n := by
  have H : defect n a b A B C=0 := by
    by_contra nz
    exact hsmall.not_ge (Int.le_of_dvd (abs_pos.mpr nz) ((abs_dvd_abs ..).mpr e))
  have ha := h.left.1
  have hb := h.right.1
  rw [h.gap] at H
  have co : 3*(a*b)^2≠0 := by
    have pa : 0<a := by omega
    have pb : 0<b := by omega
    positivity
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left co)
  simpa using (h.exact eq).decode.2

#print axioms matched
#print axioms short_defect
end ThreeCubesResearch.ThreeFactors
