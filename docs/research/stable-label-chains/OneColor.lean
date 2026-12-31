import Target
import Mathlib

open Relation

namespace StableUnion

theorem reach_eq_or_positive {V : Type*} {r : V → V → Prop} {x y : V}
    (h : ReflTransGen r x y) : x = y ∨ TransGen r x y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ edge ih =>
    exact Or.inr (ih.elim (fun h => h.symm ▸ TransGen.single edge)
      (fun walk => walk.tail edge))

/-- One representative per sink strong component is an absorbing stable set. -/
theorem reaches_one_color {V : Type} [Fintype V] (D : Digraph V)
    (color : V → V → Fin 1) : ReachesUnion D color 1 := by
  classical
  let reaches := ReflTransGen D.Adj
  let accessible (x : V) : Finset V := Finset.univ.filter (reaches x)
  let label := Fintype.equivFin V
  have mem (x y : V) : y ∈ accessible x ↔ reaches x y := by simp [accessible]
  have sub {x y : V} (h : reaches x y) : accessible y ⊆ accessible x :=
    fun z hz => (mem x z).mpr (h.trans ((mem y z).mp hz))
  let S : Set V := {v |
    (∀ y, reaches v y → (accessible v).card ≤ (accessible y).card) ∧
    (∀ y, reaches v y → (accessible y).card = (accessible v).card → label v ≤ label y)}
  have stable : StableVertices D S := by
    intro x hx y hy ne e
    have hxy : reaches x y := ReflTransGen.single e
    have same : (accessible y).card = (accessible x).card :=
      le_antisymm (Finset.card_le_card (sub hxy)) (hx.1 y hxy)
    have eq := Finset.eq_of_subset_of_card_le (sub hxy) same.ge
    have hyx : reaches y x := (mem y x).mp
      (eq ▸ ((mem x x).mpr ReflTransGen.refl))
    exact ne (label.injective (le_antisymm (hx.2 y hxy same) (hy.2 x hyx same.symm)))
  refine ⟨fun _ => S,fun _ => stable,?_⟩
  intro x
  obtain ⟨v,hv,minsize⟩ := Finset.exists_min_image (accessible x)
    (fun y => (accessible y).card) ⟨x,(mem x x).mpr ReflTransGen.refl⟩
  let tied := (accessible x).filter fun y => (accessible y).card = (accessible v).card
  obtain ⟨w,hw,minlabel⟩ := Finset.exists_min_image tied label
    ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  have hwx := (mem x w).mp (Finset.mem_filter.mp hw).1
  have hwe := (Finset.mem_filter.mp hw).2
  have hws : w ∈ S := by
    constructor
    · intro y hwy
      rw [hwe]
      exact minsize y ((mem x y).mpr (hwx.trans hwy))
    · intro y hwy size
      exact minlabel y (Finset.mem_filter.mpr ⟨(mem x y).mpr (hwx.trans hwy),size.trans hwe⟩)
  rcases reach_eq_or_positive hwx with same | walk
  · exact Or.inl ⟨0,same ▸ hws⟩
  · exact Or.inr ⟨0,w,hws,0,TransGen.mono
      (fun u v e => ⟨e,Subsingleton.elim _ _⟩) x w walk⟩

#print axioms reaches_one_color

end StableUnion
