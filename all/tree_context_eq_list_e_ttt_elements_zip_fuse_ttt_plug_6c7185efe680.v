(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_16_theories_Data_Set_TwoThreeTrees.v
   Target lemma: ttt_elements_zip_fuse
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c7185efe680.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Data.Monads.OptionMonad.

Require Import ExtLib.Programming.Extras.

Require Import ExtLib.Data.Set.TwoThreeTrees.

Import FunNotation.

Import MonadNotation.

Import MonadPlusNotation.

Require Import Coq.Lists.List.

Import ListNotations.

(* TwoThreeTrees in ExtLib is parametric in an element type [E].
   These lemmas also need a comparison function [comp]. *)
Parameter E : Type.

Parameter comp : E -> E -> comparison.

Fixpoint ttt_context_depth (c : context E) : nat :=
  match c with
  | Top_c _ => 0
  | TwoLeftHole_c _ _ c' => S (ttt_context_depth c')
  | TwoRightHole_c _ _ c' => S (ttt_context_depth c')
  | ThreeLeftHole_c _ _ _ _ c' => S (ttt_context_depth c')
  | ThreeMiddleHole_c _ _ _ _ c' => S (ttt_context_depth c')
  | ThreeRightHole_c _ _ _ _ c' => S (ttt_context_depth c')
  end.

Fixpoint ttt_elements (t : tree E) : list E :=
  match t with
  | Null_t => []
  | Two_t tl e tr => ttt_elements tl ++ e :: ttt_elements tr
  | Three_t tl el tm er tr =>
      ttt_elements tl ++ el :: ttt_elements tm ++ er :: ttt_elements tr
  end.

Fixpoint ttt_plug (c : context E) (xs : list E) : list E :=
  match c with
  | Top_c _ => xs
  | TwoLeftHole_c em tr c' => ttt_plug c' (xs ++ em :: ttt_elements tr)
  | TwoRightHole_c tl em c' => ttt_plug c' (ttt_elements tl ++ em :: xs)
  | ThreeLeftHole_c el tm er tr c' =>
      ttt_plug c' (xs ++ el :: ttt_elements tm ++ er :: ttt_elements tr)
  | ThreeMiddleHole_c tl el er tr c' =>
      ttt_plug c' (ttt_elements tl ++ el :: xs ++ er :: ttt_elements tr)
  | ThreeRightHole_c tl el tm er c' =>
      ttt_plug c' (ttt_elements tl ++ el :: ttt_elements tm ++ er :: xs)
  end.

Definition ttt_fill_elements (e : E) (l : location E) : list E :=
  match l with
  | TwoHole_l tl tr c =>
      ttt_plug c (ttt_elements tl ++ e :: ttt_elements tr)
  | ThreeLeftHole_l tl tm vr tr c =>
      ttt_plug c (ttt_elements tl ++ e :: ttt_elements tm ++ vr :: ttt_elements tr)
  | ThreeRightHole_l tl el tm tr c =>
      ttt_plug c (ttt_elements tl ++ el :: ttt_elements tm ++ e :: ttt_elements tr)
  end.

Definition ttt_mem (x : E) (t : tree E) : Prop := In x (ttt_elements t).

Fixpoint ttt_all_lt (x : E) (t : tree E) : Prop :=
  match t with
  | Null_t => True
  | Two_t tl e tr =>
      comp e x = Lt /\ ttt_all_lt x tl /\ ttt_all_lt x tr
  | Three_t tl el tm er tr =>
      comp el x = Lt /\
      comp er x = Lt /\
      ttt_all_lt x tl /\
      ttt_all_lt x tm /\
      ttt_all_lt x tr
  end.

Fixpoint ttt_all_gt (x : E) (t : tree E) : Prop :=
  match t with
  | Null_t => True
  | Two_t tl e tr =>
      comp x e = Lt /\ ttt_all_gt x tl /\ ttt_all_gt x tr
  | Three_t tl el tm er tr =>
      comp x el = Lt /\
      comp x er = Lt /\
      ttt_all_gt x tl /\
      ttt_all_gt x tm /\
      ttt_all_gt x tr
  end.

Fixpoint ttt_ordered (t : tree E) : Prop :=
  match t with
  | Null_t => True
  | Two_t tl e tr =>
      ttt_ordered tl /\
      ttt_ordered tr /\
      ttt_all_lt e tl /\
      ttt_all_gt e tr
  | Three_t tl el tm er tr =>
      ttt_ordered tl /\
      ttt_ordered tm /\
      ttt_ordered tr /\
      comp el er = Lt /\
      ttt_all_lt el tl /\
      ttt_all_gt el tm /\
      ttt_all_lt er tm /\
      ttt_all_gt er tr
  end.

Inductive ttt_balanced : tree E -> Prop :=
| ttt_balanced_Null_t :
    ttt_balanced Null_t
| ttt_balanced_Two_t :
    forall tl e tr,
      ttt_balanced tl ->
      ttt_balanced tr ->
      height_t tl = height_t tr ->
      ttt_balanced (Two_t tl e tr)
| ttt_balanced_Three_t :
    forall tl el tm er tr,
      ttt_balanced tl ->
      ttt_balanced tm ->
      ttt_balanced tr ->
      height_t tl = height_t tm ->
      height_t tm = height_t tr ->
      ttt_balanced (Three_t tl el tm er tr).

Lemma ttt_plug_fuse :
  forall c1 c2 : context E, forall xs : list E,
    ttt_plug (fuse c1 c2) xs = ttt_plug c2 (ttt_plug c1 xs).
Proof.
  intros c1 c2 xs.
  revert xs.
  induction c1 as
    [| em tr c1 IH
     | tl em c1 IH
     | el tm er tr c1 IH
     | tl el er tr c1 IH
     | tl el tm er c1 IH];
    intros xs; simpl; try rewrite IH; reflexivity.
Qed.

Lemma ttt_elements_zip :
  forall t c,
    ttt_elements (zip t c) = ttt_plug c (ttt_elements t).
Proof.
  intros t c.
  revert t.
  induction c as
    [| em tr c IH
     | tl em c IH
     | el tm er tr c IH
     | tl el er tr c IH
     | tl el tm er c IH];
    intros t; simpl; try rewrite IH; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma ttt_elements_zip_fuse :
  forall t c1 c2,
    ttt_elements (zip t (fuse c1 c2)) =
    ttt_plug c2 (ttt_plug c1 (ttt_elements t)).
Proof.
  intros t c1 c2.
  rewrite ttt_elements_zip.
  apply ttt_plug_fuse.
Qed.

End CoqLoad_6c7185efe680.
