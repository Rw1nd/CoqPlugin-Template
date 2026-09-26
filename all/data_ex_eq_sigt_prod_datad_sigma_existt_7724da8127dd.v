(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_40_theories_Generic_DerivingData.v
   Target lemma: dataD_Sigma_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7724da8127dd.
Require Import String List.

Require Import ExtLib.Data.HList.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Inductive data T : (T -> Type) -> Type :=
  | Inj : forall X, Type -> data X
  | Get : forall X, T -> data X
  | Prod : forall X, data X -> data X -> data X
  | Sigma : forall X (S : Type), (S -> data X) -> data X
  | Pi : forall X (S : Type), (S -> data X) -> data X.

Fixpoint dataD {T} {X : T -> Type} (d : data X) : Type :=
  match d with
  | Inj _ x => x
  | Get _ i => X i
  | Prod l r => prod (dataD l) (dataD r)
  | Sigma s => @sigT _ (fun v => dataD (s v))
  | Pi s => forall v : _, dataD (s v)
  end.

Fixpoint dataP {T} {X : T -> Type} (d : data X) (R : Type) : Type :=
  match d with
  | Inj _ x => x -> R
  | Get _ x => X x -> R
  | Prod l r => dataP l (dataP r R)
  | Sigma s => forall i : _, dataP (s i) R
  | Pi s => (forall i : _, dataD (s i)) -> R
  end.

Fixpoint dataMatch {T} {X : T -> Type} (d : data X) {struct d} :
  forall R : Type, dataP d R -> dataD d -> R :=
  match d as d return (forall R : Type, dataP d R -> dataD d -> R) with
  | Inj _ _ => fun _ p => p
  | Get _ _ => fun _ p => p
  | Prod l r =>
      fun _ p v => dataMatch r _ (dataMatch l _ p (fst v)) (snd v)
  | Sigma d =>
      fun _ p v =>
      match v with
      | existT _ x y => dataMatch (d x) _ (p x) y
      end
  | Pi d => fun _ p v => p v
  end.

Definition dataList (a : Type) : @data unit (fun _ => list a) :=
  @Sigma unit (fun _ => list a) bool
    (fun x =>
       match x with
       | true => @Inj unit (fun _ => list a) unit
       | false =>
           @Prod unit (fun _ => list a)
             (@Inj unit (fun _ => list a) a)
             (@Get unit (fun _ => list a) tt)
       end).


(* Extracted target lemma. *)
Lemma dataD_Sigma_exists :
  forall (T : Type) (X : T -> Type) (S : Type) (s : S -> data X)
         (v : dataD (@Sigma T X S s)),
    exists i : S, exists y : dataD (s i), v = existT _ i y.
Proof.
  intros T X S s [i y].
  exists i.
  exists y.
  reflexivity.
Qed.

End CoqLoad_7724da8127dd.
