import Dec29OrbitCoordinates

/-! An integral Eisenstein coordinate, and an identity before imposing the linear equation. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
variable (a b c : Eis) (L : ℤ)

def coord : Eis := (⟨-L,-L⟩ : Eis)*b*c+
  c*(((c*star b).im:ℤ):Eis)+b*(⟨(a*b).re,tr (a*b)⟩ : Eis)-b*(b.im:Eis)*star a

theorem ramified (iso : tr (a*b)+c.norm=0) :
    pair a b c L=(⟨1,2⟩ : Eis)*coord a b c L := by
  simp [tr,norm_formula,re_mul,im_mul] at iso
  ext <;> simp [coord,tr,pair,offset,pow_two,re_mul,im_mul]
  · linear_combination b.re*iso
  · linear_combination b.im*iso

theorem grid (iso : tr (a*b)+c.norm=0) (ne : step (a*b)≠0) :
    step (a*b)^3*level L (a*b).re (mixed a b c)-last L (a*b).re (mixed a b c)^3 =
    sum a c L*(coord a b c L).norm := by
  have hp : (a*b).norm≠0 := by
    refine (EisensteinResidual.norm_pos (z:=a*b) ?_).ne'
    intro h
    apply ne
    rw [h]
    rfl
  have e : step (a*b)-(a*b).re=c.norm := by
    unfold tr at iso
    unfold step
    omega
  have f := factor (a*b) (mixed a b c) L (mixed_norm a b c iso)
  dsimp only at f
  rw [←sum_eq,e,←pair_eq,ramified a b c L iso,map_mul _ (⟨1,2⟩ : Eis)] at f
  have h : (⟨1,2⟩ : Eis).norm=3 := by rw [norm_formula]; norm_num
  rw [h] at f
  apply mul_left_cancel₀ hp
  rw [map_mul] at f ⊢
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination f

theorem cubes (iso : tr (a*b)+c.norm=0) (ne : step (a*b)≠0)
    (bal : (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im) :
    let p := coord a b c L
    p.re^3+p.im^3+last L (a*b).re (mixed a b c)^3 =
      step (a*b)^3*level L (a*b).re (mixed a b c) := by
  have f := grid a b c L iso ne
  rw [(linear a b c L).mpr bal,ramified a b c L iso,norm_formula] at f
  have j (x : Eis) : step ((⟨1,2⟩:Eis)*x)=x.re+x.im := by
    simp [step,re_mul,im_mul]
    ring
  rw [j] at f
  dsimp only
  linear_combination -f

#print axioms ramified
#print axioms grid
#print axioms cubes

end ThreeCubesResearch.FOrbit
