import Dec30SecHensel
import Dec29RootBarrierTarget

/-! Every admissible level has a liftable residue class missed by the rotated secant in every order. -/
namespace ThreeCubesResearch.SecantMap

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
set_option maxHeartbeats 840000

def Miss (n x y u : ℤ) := ¬ ∃ z : ℚ, ImageAt n ((x:ℚ)+y) ((x:ℚ)-y) u z

theorem exclude {n x y u : ℤ} (hn : n≠0) (he : Excluded n x y u) : Miss n x y u := by
  have hs : x+y≠0 := by
    intro h
    apply he.1
    exact_mod_cast (congrArg (fun k : ℤ => (k:F)) h)
  have ht : top ((↑(x+y:ℤ)):F) u≠0 := by rw [Int.cast_add];exact he.2.1
  rintro ⟨z,hz⟩
  have hi : ImageAt n (x+y:ℤ) (x-y:ℤ) u z := by
    push_cast
    exact hz
  obtain ⟨a,b,ha,hb⟩ := local_eq (l:=x-y) hn hs ht hi
  rw [Int.cast_add,Int.cast_sub] at hb
  exact he.2.2 a b ha hb

theorem exclude_six {n x y u : ℤ} (hn : n≠0)
    (he : Six (Excluded n) (x:F) (y:F) (u:F)) : Six (Miss n) x y u := by
  obtain ⟨a,b,c,d,e,f⟩ := he
  exact ⟨exclude hn a,exclude hn b,exclude hn c,exclude hn d,exclude hn e,exclude hn f⟩

theorem congruences {n : ℤ} (ha : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    {r s t : F} (hr : r≠0) (hn : r^3+s^3+t^3=(n:F)) (m : ℕ) (hm : 0< m) :
    ∃ x y u : ℤ, (x:F)=r ∧ (y:F)=s ∧ (u:F)=t ∧
      n≡x^3+y^3+u^3 [ZMOD (m:ℤ)] := by
  obtain ⟨T,row,_⟩ := (RootBarrier.upper_iff n).mpr ha
  obtain ⟨k,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 17 (by decide)
  have hd' : 0< d := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at he;omega)
  have hv : ((d:ℤ):F)≠0 := fun h => hd (by exact_mod_cast ((cast_zero _).mp h))
  have hT : n≡(T d 0)^3+(T d 1)^3+(T d 2)^3 [ZMOD (d:ℤ)] :=
    Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide : 2≠0)).trans (row.precise d hd'))
  obtain ⟨x,y,u,hx,hy,hu,h⟩ := start hv hT hn
  have h0 : (↑(17*(d:ℤ)):F)=0 := (cast_zero _).mpr (dvd_mul_right _ _)
  have h1 : 17*(d:ℤ)∣x^3+(y^3+u^3-n) := by
    convert h using 1
    ring
  obtain ⟨X,hX,hh⟩ := powers h0 (hx ▸ hr) h1 k
  refine ⟨X,y,u,hX.trans hx,hy,hu,Int.modEq_iff_dvd.mpr ?_⟩
  rw [he]
  push_cast
  have hdiv : 17^k*(d:ℤ)∣17^k*(17*(d:ℤ)) := ⟨17,by ring⟩
  rw [show X^3+y^3+u^3-n=X^3+(y^3+u^3-n) by ring]
  exact hdiv.trans hh

#print axioms exclude_six
#print axioms congruences

end ThreeCubesResearch.SecantMap
