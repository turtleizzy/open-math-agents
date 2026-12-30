import Dec30QCTunnelBlocked
import Dec30QCTunnelApart
import Dec30QCTunnelThin

/-! The grid crossing and the functional transport preclude a table at all sufficiently large sites. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {g : ℕ → Pt → ℤ}

theorem Table.impossible (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (pc : 0 < C) (cl : C < L)
    (lp : (p:ℤ) ≤ L) (lq : (q:ℤ) ≤ L)
    (rate : 2*K*(↑(p*q:ℕ):ℤ)^2 < C^2) (det : Restricted p q A F K) : False := by
  let J := cutoff N R
  let G := Zone p q J A F C
  let S (x : Site) := ∃ y : Site, J ≤ rad y ∧ y.1=0 ∧
    ∃ u v : Pt, Thin A F C (scale p q y) u ∧ Thin A F C (scale p q x) v ∧ area u v=0
  have wit (x : Site) (a : J ≤ rad x) (h : ¬ G x) :
      ∃ v, Thin A F C (scale p q x) v := by
    have l : ¬Firm A F C (scale p q x) := fun k => h ⟨a,k⟩
    unfold Firm at l
    push Not at l
    obtain ⟨v,hv,nz,b⟩ := l
    exact ⟨v,hv,nz,b⟩
  have large : N ≤ J := by unfold J cutoff; omega
  apply tr.block f pr pk pc cl det large
  apply Axes.component (S:=S) (N:=J) (by unfold J cutoff; omega)
  · intro x a b d
    obtain ⟨v,h⟩ := wit x a b
    exact ⟨x,a,d,v,v,h,h,by unfold area; ring⟩
  · rintro x a _ e ⟨y,b,d,u,v,hu,hv,k⟩
    have xp : scale p q x=p^x.1 := by simp [scale,e]
    have yq : scale p q y=q^y.2 := by simp [scale,d]
    rw [xp] at hv
    rw [yq] at hu
    apply tr.apart f pr pk lp lq (i:=x.1) (j:=y.2) (by unfold rad at a; omega)
      (by unfold rad at b; omega) hv.mem hu.mem hv.nz hu.nz (hv.len_le pc) (hu.len_le pc)
    exact area_flip k
  · rintro x y _ b _ no h ⟨z,d,e,u,v,hu,hv,eq⟩
    obtain ⟨w,hw⟩ := wit y b no
    have sy := span pr h.rev
    rw [comm y x] at sy
    have vw := direction f pr pk pc rate det (span pr h) sy (scale_smooth _)
      (scale_smooth _) hv hw
    exact ⟨z,d,e,u,w,hu,hw,area_trans eq vw hv.nz⟩

theorem widths (p q : ℕ) (pk : 0 < K) :
    ∃ C L : ℤ, 0 < C ∧ C < L ∧ (p:ℤ) ≤ L ∧ (q:ℤ) ≤ L ∧
      2*K*(↑(p*q:ℕ):ℤ)^2 < C^2 := by
  let C := 2*K*(↑(p*q:ℕ):ℤ)^2+1
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C,C+p+q+1,pc,by omega,by omega,by omega,?_⟩
  apply lt_of_lt_of_le _ (le_self_pow₀ (by omega : 1 ≤ C) (by decide))
  unfold C
  omega

#print axioms Table.impossible
#print axioms widths

end
end Tunnel

end ThreeCubesResearch.QC
