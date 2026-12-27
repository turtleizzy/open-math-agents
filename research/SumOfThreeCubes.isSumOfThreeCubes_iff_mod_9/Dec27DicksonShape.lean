import Dec27DicksonRow

/-! The limiting factors move over the whole nonzero real product surface. -/

noncomputable section
namespace ThreeCubesResearch.Dickson
open Filter Topology
variable {n l m w r p s q t S x y z : ℤ}

namespace Base
variable (b : Base n l m w)

def X₀ : ℝ := (b.a:ℝ)/(↑(A n l w):ℝ)*((n:ℝ)*P n l*(↑(L n l):ℝ)^2)
def Y₀ : ℝ := (b.b:ℝ)/(↑(B n l w):ℝ)*((n:ℝ)*P n l/(↑(L n l):ℝ))
def Z₀ : ℝ := (b.c:ℝ)/(↑(B n l (-w)):ℝ)*((n:ℝ)*P n l/(↑(L n l):ℝ))

def shape (u : ℝ × ℝ) : ℝ × ℝ × ℝ := (b.X₀/(u.1*u.2),b.Y₀*u.1,b.Z₀*u.2)

theorem leading_product : 3*b.X₀*b.Y₀*b.Z₀ = 1 := by
  have h : A n l w * B n l w * B n l (-w) = (n*P n l)^3 * (3*b.a*b.b*b.c) :=
    (split b.total).trans (by rw [b.seed.prod])
  obtain ⟨na,nb,nc⟩ := b.numerators
  have da : (↑(A n l w):ℝ)≠0 := by exact_mod_cast na
  have db : (↑(B n l w):ℝ)≠0 := by exact_mod_cast nb
  have dc : (↑(B n l (-w)):ℝ)≠0 := by exact_mod_cast nc
  have dl : (↑(L n l):ℝ)≠0 := by exact_mod_cast b.chart.bounds.2.1.ne'
  have e := congrArg (fun z : ℤ => (z:ℝ)) h
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at e
  unfold X₀ Y₀ Z₀
  field_simp
  linear_combination -e

theorem attainable {X Y Z : ℝ} (h : 3*X*Y*Z=1) :
    ∃ u v : ℝ, u≠0 ∧ v≠0 ∧ b.shape (u,v)=(X,Y,Z) := by
  have h₀ := b.leading_product
  have j : b.Y₀≠0 := by intro e;rw [e] at h₀;norm_num at h₀
  have k : b.Z₀≠0 := by intro e;rw [e] at h₀;norm_num at h₀
  have y : Y≠0 := by intro e;rw [e] at h;norm_num at h
  have z : Z≠0 := by intro e;rw [e] at h;norm_num at h
  refine ⟨Y/b.Y₀,Z/b.Z₀,div_ne_zero y j,div_ne_zero z k,?_⟩
  dsimp [shape]
  rw [mul_div_cancel₀ _ j,mul_div_cancel₀ _ k]
  congr 1
  field_simp
  linear_combination h₀/3-h/3

theorem direct {X Y Z : ℝ} (h : 3*X*Y*Z=1) {D : Set (ℝ × ℝ × ℝ)}
    (hd : D ∈ 𝓝 (X,Y,Z)) :
    ∃ r p s q : ℤ, Pair b r p s q ∧ b.shape ((r:ℝ)/p,(s:ℝ)/q) ∈ D := by
  obtain ⟨u,v,nu,nv,eq⟩ := b.attainable h
  have ct : ContinuousAt b.shape (u,v) := by
    unfold shape
    fun_prop (disch := exact mul_ne_zero nu nv)
  rw [←eq] at hd
  obtain ⟨U,hU,V,hV,prod⟩ := mem_nhds_prod_iff.mp (ct.preimage_mem_nhds hd)
  obtain ⟨_,_,hu,subu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,_,hv,subv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨r,p,s,q,W,lr,ls⟩ := b.pair (hu.1.trans hu.2) (hv.1.trans hv.2)
  exact ⟨r,p,s,q,W,prod (Set.mk_mem_prod (subu lr) (subv ls))⟩

end Base
#print axioms Base.direct
end ThreeCubesResearch.Dickson
