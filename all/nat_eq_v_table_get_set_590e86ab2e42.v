(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringFunTable_get_set_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_590e86ab2e42.
From Stdlib Require Import String.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import SearchTree.

From VFA Require Import ADT.

Import ADT.FunTableExamples.StringFunTable.

Import ADT.StringListsTableExamples.StringListsTable.

Import StringTreeETableExample.StringTreeETable.

Import OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.

Import NicelyEncapsulatedExample.StringTreeETableEncapsulated.

Theorem StringFunTable_get_set_eq :
  forall (k : nat) (v : ADT.FunTableExamples.StringFunTable.V)
         (t : ADT.FunTableExamples.StringFunTable.table),
    ADT.FunTableExamples.StringFunTable.get k
      (ADT.FunTableExamples.StringFunTable.set k v t) = v.
Proof.
  intros k v t.
  apply ADT.FunTableExamples.StringFunTable.get_set_same.
Qed.


(* Extracted target lemma. *)
Theorem StringFunTable_get_set_shadow :
  forall (k j : nat) (v1 v2 : ADT.FunTableExamples.StringFunTable.V)
         (t : ADT.FunTableExamples.StringFunTable.table),
    ADT.FunTableExamples.StringFunTable.get j
      (ADT.FunTableExamples.StringFunTable.set k v2
         (ADT.FunTableExamples.StringFunTable.set k v1 t)) =
    ADT.FunTableExamples.StringFunTable.get j
      (ADT.FunTableExamples.StringFunTable.set k v2 t).
Proof.
  intros k j v1 v2 t.
  destruct (Nat.eq_dec j k) as [Hjk | Hjk].
  - subst j.
    rewrite StringFunTable_get_set_eq.
    rewrite StringFunTable_get_set_eq.
    reflexivity.
  - assert (k <> j) as Hkj.
    { intro Heq.
      apply Hjk.
      symmetry.
      exact Heq. }
    rewrite
      (ADT.FunTableExamples.StringFunTable.get_set_other k j v2
         (ADT.FunTableExamples.StringFunTable.set k v1 t) Hkj).
    rewrite
      (ADT.FunTableExamples.StringFunTable.get_set_other k j v1 t Hkj).
    rewrite
      (ADT.FunTableExamples.StringFunTable.get_set_other k j v2 t Hkj).
    reflexivity.
Qed.

End CoqLoad_590e86ab2e42.
