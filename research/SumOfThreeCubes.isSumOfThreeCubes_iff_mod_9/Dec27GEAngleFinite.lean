import Dec27GEAngle
import Dec27GEDiagonal

/-! Three types of smooth residue sufficient for the angle of norm 21. -/
namespace ThreeCubesResearch.Dec27GE.Angle

variable {p : ℕ} [Fact p.Prime]

def Smooth (m : ZMod p) : Prop :=
  (∃ b c : ZMod p, 9*(b^3+827584*c^3)=m ∧ (b≠0 ∨ 827584*c≠0)) ∨
  (∃ a t : ZMod p, F a t 1 0=m ∧ m≠0) ∨
  (m=0 ∧ 5<p ∧ ∃ u : ZMod p, u^2-6*u+21=0 ∧ u≠0 ∧ 2*u-6≠0)

private theorem from_root {m u : ZMod p} (hz : m=0) (hp : 5<p)
    (h : u^2-6*u+21=0) (hu : u≠0) (hh : 2*u-6≠0) : Smooth m :=
  Or.inr (Or.inr ⟨hz,hp,u,h,hu,hh⟩)

private theorem from_noncube {m c : ZMod p} (hz : m=0) (hp : 5≤p)
    (non : ¬ ∃ z : ZMod p, z^3=c) : Smooth m := by
  have pp : p.Prime := Fact.out
  have hc : c≠0 := fun h => non ⟨0,by rw [h];norm_num⟩
  have mod3 : p%3≠0 := by
    intro hd
    exact (show p≠3 by omega)
      ((pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide)).symm
  have hm : p%3=1 := by
    by_contra ne
    apply non
    refine ⟨c^((2*p-1)/3),?_⟩
    rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one hc]
    simp
  let w : ZMod p := c^(p/3)
  have n1 : w≠1 := fun he => non (MAHall.cube_of_pow (m:=p/3) (by omega) (by omega) he)
  have e : w^3=1 := by
    unfold w
    rw [←pow_mul,show p/3*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one hc]
  have e' := (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
    linear_combination e)).resolve_left (sub_ne_zero.mpr n1)
  let z := 2*w+1
  have he : z^2= -3 := by unfold z; linear_combination 4*e'
  have nz (a : ℕ) (ha : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha lt ((ZMod.natCast_eq_zero_iff a p).mp e)
  have h2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have hw : z≠0 := by
    intro e0
    rw [e0] at he
    exact h3 (by linear_combination he)
  have h4 : (4:ZMod p)*z≠0 := mul_ne_zero (nz 4 (by decide) (by omega)) hw
  by_cases h0 : 3+2*z=0
  · apply from_root (u:=3-2*z) hz (by omega)
    · linear_combination 4*he
    · intro hf
      exact mul_ne_zero h2 h3 (by linear_combination h0+hf)
    · intro hf
      exact h4 (by linear_combination -hf)
  · refine from_root (u:=3+2*z) hz (by omega) ?_ h0 ?_
    · linear_combination 4*he
    · intro hf
      exact h4 (by linear_combination hf)

private theorem exceptional {m : ZMod p} (hp : 5≤p)
    (h3 : p-1=3*(p/3)) (non : ¬ ∃ a : ZMod p, a^3=63)
    (e : ∃ d : ZMod p, 224*d^3=63^2) : Smooth m := by
  by_cases hz : m=0
  · exact from_noncube hz hp non
  obtain ⟨d,hd⟩ := e
  have hc : (63:ZMod p)≠0 := fun h => non ⟨0,by rw [h];norm_num⟩
  right
  left
  obtain ⟨r,hr|hr|hr⟩ := Diagonal.classes h3 (by omega) hc non m
  · exact ⟨r,2*r,by rw [small];linear_combination hr,hz⟩
  · exact ⟨r,3*r,by rw [small];linear_combination hr,hz⟩
  · exact ⟨2*d*r,d*r,by rw [small];linear_combination r^3*hd+hr,hz⟩

private theorem seven : ¬ ∃ a : ZMod 7, a^3=827584 := by decide

section
set_option maxRecDepth 4096

local instance : Fact (Nat.Prime 67) := ⟨by decide⟩
local instance : Fact (Nat.Prime 193) := ⟨by decide⟩

private theorem exceptional67 (m : ZMod 67) : Smooth m := by
  exact exceptional (by decide) (by decide) (by decide) ⟨36,by decide⟩

private theorem exceptional193 (m : ZMod 193) : Smooth m := by
  exact exceptional (by decide) (by decide) (by decide) ⟨107,by decide⟩

theorem finite (hp : 5≤p) (m : ZMod p) : Smooth m := by
  have pp : p.Prime := Fact.out
  have nz (a : ℕ) (ha : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha lt ((ZMod.natCast_eq_zero_iff a p).mp e)
  have h2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have h9 : (9:ZMod p)≠0 := by rw [show (9:ZMod p)=3^2 by ring]; exact pow_ne_zero _ h3
  by_cases hc : (827584:ZMod p)=0
  · have eq : (2:ZMod p)^6*67*193=0 := by linear_combination hc
    rcases mul_eq_zero.mp eq with h|h
    · have h67 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ h2)
      have dv := (ZMod.natCast_eq_zero_iff 67 p).mp h67
      have pe := ((show Nat.Prime 67 by decide).eq_one_or_self_of_dvd p dv).resolve_left pp.ne_one
      subst p
      exact exceptional67 m
    · have dv := (ZMod.natCast_eq_zero_iff 193 p).mp h
      have pe := ((show Nat.Prime 193 by decide).eq_one_or_self_of_dvd p dv).resolve_left pp.ne_one
      subst p
      exact exceptional193 m
  by_cases hm : m=0
  · by_cases c : ∃ z : ZMod p, z^3=827584
    · obtain ⟨z,hz⟩ := c
      exact Or.inl ⟨-z,1,by rw [hm];linear_combination -9*hz,
        Or.inr (by simpa using hc)⟩
    exact from_noncube hm hp c
  have rep : ∃ b c : ZMod p, b^3+827584*c^3=m/9 := by
    by_cases p7 : p=7
    · subst p
      exact Diagonal.noncube seven _
    exact Diagonal.all p7 _ _ hc
  obtain ⟨b,c,e⟩ := rep
  have h : 9*(b^3+827584*c^3)=m := by rw [e]; field_simp
  refine Or.inl ⟨b,c,h,?_⟩
  by_contra! hz
  have cc := (mul_eq_zero.mp hz.2).resolve_left hc
  apply hm
  rw [←h,hz.1,cc]
  ring

end

#print axioms finite

end ThreeCubesResearch.Dec27GE.Angle
