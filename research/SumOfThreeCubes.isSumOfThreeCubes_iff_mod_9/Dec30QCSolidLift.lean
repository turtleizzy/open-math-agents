import Dec30QCSolidCertify
import Dec30QCSolidPath

/-! Every primitive ordered representation at a noncube level admits the test with any prescribed twist avoidance. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

variable {n m x y z : ℤ}

theorem lift (hn : ¬∃ c : ℤ, c^3=n)
    (hm : 0 < m) (hm₁ : 30 ∣ m) (h : Primitive x y z)
    (he : x^3+y^3+z^3=n) (hs : ¬3 ∣ y+z) :
    ∃ (d : Key) (L : ℤ), Test n m d L (y+z) ∧
      d.T*x=L+d.A*(y+z) ∧ d.T^2*y=d.Y L (y+z) := by
  obtain ⟨k,hk,hu⟩ := choose_k x hs
  have eq : (beta y z).re^3+(beta y z).im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination he
  have hb : beta y z ≠ 0 := by rintro r; rw [r] at eq; exact hn ⟨x,by simpa using eq⟩
  obtain ⟨q₀,_,P,_,_,H,hq,_,_,_,_,_,_,_,hd⟩ := short_lift hn eq
  obtain ⟨u,v,q,pool,cop,shape,norm,div,sep⟩ := pool_line (k:=k) hn he hs h hm hm₁ hb
    (EisensteinResidual.norm_pos H.nonzero) hq hd H.col
  obtain ⟨a,b,c,hc,ht,hg,hv⟩ := path he hb (norm_beta_one hs) shape norm div sep
  let d := ofColumn (q 0) a b c
  exact ⟨d,d.T*x-d.A*(y+z),certifies ht hg he pool hc cop hv hs hk hu,
    by ring,ht.marked_pair.1.symm⟩

theorem ordered_iff (hn : ¬∃ c : ℤ, c^3=n)
    (hm : 0 < m) (hm₁ : 30 ∣ m) (h : Primitive x y z) :
    x^3+y^3+z^3=n ∧ ¬3 ∣ y+z ↔
    ∃ (d : Key) (L : ℤ), Test n m d L (y+z) ∧
      d.T*x=L+d.A*(y+z) ∧ d.T^2*y=d.Y L (y+z) := by
  refine ⟨fun g => lift hn hm hm₁ h g.1 g.2,?_⟩
  rintro ⟨d,L,g,hx,hy⟩
  obtain ⟨a,b,c,eq,he,ha,hb⟩ := g.recovers
  have t : d.T ≠ 0 := by have := g.ct; omega
  have e : x=a := mul_left_cancel₀ t (hx.trans ha.symm)
  have f : y=b := mul_left_cancel₀ (pow_ne_zero 2 t) (hy.trans hb.symm)
  have l : z=c := by omega
  exact ⟨by rw [e,f,l]; exact eq,g.ee⟩

#print axioms lift
#print axioms ordered_iff

end Flag.Solid

end ThreeCubesResearch.QC
