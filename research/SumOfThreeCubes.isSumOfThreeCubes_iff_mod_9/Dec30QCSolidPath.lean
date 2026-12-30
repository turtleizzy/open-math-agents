import Dec30QCSolidShift
import Dec30QCFlagDigits
import Dec30QCOrbitIff

/-! Prime avoidance for two nearby values of the twist norm suffices to produce a primitive column. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

def Separates (q : ℤ → Eis) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (q 0).norm →
    ¬(p:ℤ) ∣ 6 ∧ ¬((p:ℤ)^2 ∣ (q 0).norm ∧ (p:ℤ)^2 ∣ (q p).norm)

structure Axis (n x y z k : ℤ) (u : Vec Eis) (q a b c : Eis) : Prop where
  col : Column q a b c x y z
  digit : Digits a b c k
  qa : (q.norm:ZMod 3)=1
  first : let L := packet n (Sim.rotated u)
          ((beta y z).norm:Eis)*a=star (beta y z)*(L.s-W*x*L.t)
  third : let L := packet n (Sim.rotated u)
          ((beta y z).norm:Eis)*c=star W*x*L.s+W*(x:Eis)^2*L.t+L.r

variable {n x y z k : ℤ} {u v : Vec Eis}

theorem axis {q : Eis} (he : x^3+y^3+z^3=n) (hb : beta y z ≠ 0)
    (hm : ((beta y z).norm:ZMod 3)=1) (hs : Shape u k)
    (hn : N (n:Eis) u=q*beta y z) (hd : beta y z ∣ ev (x:Eis) u) :
    ∃ a b c, Axis n x y z k u q a b c := by
  let g := Sim.rotated u
  have hq := hs.multiplier hm hn
  have nq : q ≠ 0 := by intro r; rw [r] at hq; norm_num at hq
  have hg : Shape g k := by
    constructor
    · exact hs.r
    · simp [g,Sim.rotated,hs.s]
    · simp [g,Sim.rotated,hs.t,j_fix]
  have hr := Sim.rotation n x u
  obtain ⟨a,b,c,ht,h₁,h₂,h₃⟩ := frame nq he (hr.2.trans hn) hb (hr.1.symm ▸ hd)
  exact ⟨a,b,c,ht,digits (hg.packed n) hm h₁ h₂ h₃,hq,h₁,h₃⟩

theorem rotates (u v : Vec Eis) (t : ℤ) :
    Sim.rotated (shift u t v)=shift (Sim.rotated u) t (Sim.rotated v) := by
  apply Vec.ext <;> simp only [shift,Sim.rotated] <;> ring

theorem path {q : ℤ → Eis} (he : x^3+y^3+z^3=n) (hb : beta y z ≠ 0)
    (hm : ((beta y z).norm:ZMod 3)=1)
    (hs : ∀ t, Shape (shift u t v) k)
    (hn : ∀ t, N (n:Eis) (shift u t v)=q t*beta y z)
    (hd : ∀ t, beta y z ∣ ev (x:Eis) (shift u t v))
    (sep : Separates q) :
    ∃ a b c, Clean a c ∧ Column (q 0) a b c x y z ∧
      Digits a b c k ∧ ((q 0).norm:ZMod 3)=1 := by
  choose a b c h using fun t => axis he hb hm (hs t) (hn t) (hd t)
  have nz (t) : c t ≠ 0 := by
    intro e
    have h₁ := (h t).digit.unit
    rw [e] at h₁
    norm_num at h₁
  refine ⟨_,_,_,?_,(h 0).col,(h 0).digit,(h 0).qa⟩
  rintro p hp ⟨pa,pc⟩
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hd : 3 ∣ (c 0).norm :=
      (show (3:ℤ) ∣ 3^2 by decide).trans (cast_norm (m:=3) pc)
    exact nz3.mp (by rw [(h 0).digit.unit]; decide) hd
  have dd := common hp hp3 (h 0).col (nz 0) pa pc
  obtain ⟨h₆,hp'⟩ := sep p hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans dd)
  have nz' : ((beta y z).norm:Eis) ≠ 0 :=
    Int.cast_ne_zero.mpr (EisensteinResidual.norm_pos hb).ne'
  apply hp'
  refine ⟨dd,common hp hp3 (h p).col (nz p) ?_ ?_⟩
  · apply propagate (n:=n) (g:=Sim.rotated u) (d:=Sim.rotated v) (u:=0)
      (v:=star (beta y z)) (w:= -star (beta y z)*W*x) nz' hp h₆ _ pa
    intro t
    have e := (h t).first
    dsimp only at e
    rw [rotates] at e
    linear_combination e
  · apply propagate (n:=n) (g:=Sim.rotated u) (d:=Sim.rotated v) (u:=1)
      (v:=star W*x) (w:=W*(x:Eis)^2) nz' hp h₆ _ pc
    intro t
    have e := (h t).third
    dsimp only at e
    rw [rotates] at e
    linear_combination e

#print axioms axis
#print axioms path

end Flag.Solid

end ThreeCubesResearch.QC
