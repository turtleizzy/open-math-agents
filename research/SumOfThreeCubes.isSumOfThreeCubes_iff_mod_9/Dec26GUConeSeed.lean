import Dec26GUConeGlobal

/-! An explicit seed from two unit cube roots. -/
namespace ThreeCubesResearch.GUCone

section
variable {K : Type*} [CommRing K]

def coeff (n : K) := n^2+3*n+3
def lead (n : K) := 2*n^2+5*n+5
def block (n : K) := 3*(n+3)*coeff n*lead n*
    ((n+3)^2*coeff n^2+lead n^3)*((n+3)^3*coeff n^2+lead n^3)
def Cubes (K : Type*) [CommRing K] : Prop :=
  ∀ x : K, IsUnit x → ∃ y : K, y^3=x ∧ IsUnit y

theorem seed_row {n g : K} (he : coeff n*g^3 = -1) :
    let q := -lead n*g^2
    let z := -(n+1)*g
    let r := (n+2)*g
    Row n q z r (g^2) ∧ z+r=g ∧ Norm g z (g^2) = -g ∧
    coeff n^2*q^3 = -lead n^3 := by
  dsimp only
  constructor
  · constructor
    · unfold coeff at he
      unfold lead
      linear_combination -(n+3)*he
    unfold lead
    ring
  refine ⟨by ring,?_,?_⟩
  · unfold Norm
    unfold coeff at he
    linear_combination g*he
  linear_combination -lead n^3*(coeff n*g^3-1)*he

theorem seed {n : K} (hb : IsUnit (block n)) (hc : Cubes K) : Seed n := by
  unfold block at hb
  simp only [IsUnit.mul_iff] at hb
  obtain ⟨⟨⟨⟨⟨h₃,hN⟩,hD⟩,hA⟩,h₂⟩,h₅⟩ := hb
  obtain ⟨U,hU⟩ := hD
  obtain ⟨g,hg,ug⟩ := hc (-(↑(U⁻¹) : K)) (U⁻¹).isUnit.neg
  have he : coeff n*g^3= -1 := by rw [hg,←hU,mul_neg,Units.mul_inv]
  let q := -lead n*g^2
  let z := -(n+1)*g
  let r := (n+2)*g
  obtain ⟨o,hr,hn,hq⟩ := seed_row he
  have hl : IsUnit ((n+3)^2-q^3) := by
    apply isUnit_of_mul_isUnit_left (y:=coeff n^2)
    rw [show ((n+3)^2-q^3)*coeff n^2=(n+3)^2*coeff n^2+lead n^3 by
      unfold q
      linear_combination -hq]
    exact h₂
  have hw : IsUnit (q-(n+3)) := by
    apply isUnit_of_mul_isUnit_left (y:=-(q^2+q*(n+3)+(n+3)^2)*coeff n^2)
    rw [show (q-(n+3))*(-(q^2+q*(n+3)+(n+3)^2)*coeff n^2)=
        (n+3)^3*coeff n^2+lead n^3 by
      unfold q
      linear_combination -hq]
    exact h₅
  obtain ⟨w,ew,_⟩ := hc _ hw
  refine ⟨w,q,z,r,g^2,by linear_combination -ew,o,h₃,hN,hA.neg.mul (ug.pow 2),hl,?_,?_⟩
  · unfold z r
    rw [hr,hn]
    exact ug.neg
  unfold z r
  rw [hr,hn,neg_add_cancel]

end

theorem fixed {n : ℤ} {m : ℕ} (hm : 1<m) (hb : IsCoprime (m:ℤ) (block n))
    (hc : Cubes (ZMod m)) : Partial n m := by
  apply global hm
  apply seed _ hc
  obtain ⟨x,y,e⟩ := hb
  have em := congrArg (fun t : ℤ => (t:ZMod m)) e
  unfold block coeff lead at em ⊢
  push_cast at em
  rw [ZMod.natCast_self,mul_zero,zero_add] at em
  exact isUnit_of_mul_isUnit_right (em.symm ▸ isUnit_one)

#print axioms seed
#print axioms fixed
end ThreeCubesResearch.GUCone
