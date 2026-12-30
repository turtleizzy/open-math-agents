import Dec30NXCommonFinite

/-! A uniform exponent for all unit factors at primes below a prescribed threshold. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {X : Eis} {p r y : ℕ}

theorem period_part (u : IsCoprime X.norm (p:ℤ)) (hp : 0<p) :
    ∃ t : ℕ, 0<t ∧ t≤p^24 ∧ EqE ((p:ℤ)^12) 1 (X^t) := by
  letI : NeZero (p^12) := ⟨pow_ne_zero _ hp.ne'⟩
  let f : Fin (p^24+1) → ZMod (p^12) × ZMod (p^12) :=
    fun i => ((X^i.val).re,(X^i.val).im)
  obtain ⟨i,j,w,l⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,←pow_add]
    exact Nat.lt_succ_self _)
  wlog h : i<j generalizing i j
  · exact this j i w.symm l.symm (lt_of_le_of_ne (le_of_not_gt h) w.symm)
  have d : EqE ((p:ℤ)^12) (X^i.val) (X^j.val) := by
    have e : ((p^12:ℕ):ℤ)=(p:ℤ)^12 := by push_cast; rfl
    rw [←e]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst l),
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd l)⟩
  refine ⟨j.val-i.val,by omega,by omega,Sync.unique (X:=X^i.val) ?_ ?_⟩
  · rw [map_pow];exact u.pow_left.pow_right
  rw [mul_one,←pow_add,Nat.add_sub_of_le (by omega)]
  exact d

def period (y : ℕ) : ℕ := (y^24).factorial

theorem period_pos (y : ℕ) : 0<period y := Nat.factorial_pos _

theorem periodic (u : IsCoprime X.norm (p:ℤ)) (hp : 0<p) (l : p≤y)
    (d : period y∣r) : EqE ((p:ℤ)^12) 1 (X^r) := by
  obtain ⟨t,a,b,c⟩ := period_part u hp
  obtain ⟨v,w⟩ := (Nat.dvd_factorial a (b.trans (Nat.pow_le_pow_left l 24))).trans d
  rw [w,pow_mul]
  simpa using c.pow v

#print axioms periodic

end Common

end ThreeCubesResearch.NX
