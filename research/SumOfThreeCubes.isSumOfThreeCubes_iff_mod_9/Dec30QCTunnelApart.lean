import Dec30QCTunnelCollision
import Dec30QCTunnelPrimitive

/-! Parallel short witnesses cannot occur far out on both prime axes. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {g : ℕ → Pt → ℤ}

def cutoff (N : ℕ) (R : ℤ) : ℕ := 2*(N+(R^2).natAbs+1)+2

theorem after_cut (hp : p.Prime) (h : cutoff N R ≤ i) (z : i ≤ 2*j+1) :
    N ≤ p^j ∧ R^2 < (↑(p^j:ℕ):ℤ) := by
  have b : j < p^j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le j)
  unfold cutoff at h
  omega

theorem Table.apart (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (lp : (p:ℤ) ≤ L) (lq : (q:ℤ) ≤ L)
    (ix : cutoff N R ≤ i) (jy : cutoff N R ≤ j)
    (hu : cell A F (p^i) u) (hv : cell A F (q^j) v)
    (au : active u) (av : active v) (lu : len u ≤ (↑(p^i:ℕ):ℤ))
    (lv : len v ≤ (↑(q^j:ℕ):ℤ)) : area u v ≠ 0 := by
  intro h
  obtain ⟨d,a,b,nd,co,eu,fu⟩ := Axes.primitive au
  have eq : v.1*b=v.2*a := by
    unfold area at h
    rw [eu,fu] at h
    apply mul_left_cancel₀ nd
    linear_combination -h
  obtain ⟨e,ev,fv⟩ := Axes.content co eq
  have ne : e ≠ 0 := by intro h0; simp [active,ev,fv,h0] at av
  have du : u=(d*a,d*b) := Prod.ext eu fu
  have dv : v=(e*a,e*b) := Prod.ext ev fv
  rw [du] at hu lu au
  rw [dv] at hv lv
  have aw : active (a,b) := by
    by_contra h
    simp [active] at h
    simp [active,h.1,h.2] at au
  obtain ⟨k,kd,ka,kl⟩ := single_axis (v:=(a,b)) f pr.left nd co hu lu
  obtain ⟨l,ld,la,ll⟩ := single_axis (v:=(a,b)) f pr.right ne co hv lv
  obtain ⟨kn,kr⟩ := after_cut pr.left ix kd
  obtain ⟨ln,lr⟩ := after_cut pr.right jy ld
  have cop := ((Nat.coprime_primes pr.left pr.right).mpr pr.apart).pow k l
  have px := pow_pos pr.left.pos k
  have py := pow_pos pr.right.pos l
  have pl : 0 < L := lt_of_lt_of_le (by exact_mod_cast pr.left.pos) lp
  rcases le_total (p^k) (q^l) with le | le
  · exact tr.crash f pr pk pl (Or.inr rfl) (X:=p^k)
      ⟨k,0,by simp⟩ kn kr le (kl.trans (mul_le_mul_of_nonneg_right lp (by positivity))) aw
      (ka.join f la px py cop)
  · exact tr.crash f pr pk pl (Or.inl rfl) (X:=q^l)
      ⟨0,l,by simp⟩ ln lr le (ll.trans (mul_le_mul_of_nonneg_right lq (by positivity))) aw
      (la.join f ka py px cop.symm)

#print axioms Table.apart

end
end Tunnel

end ThreeCubesResearch.QC
