(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_32_theories_Programming_Show.v
   Target lemma: render_string_iter_show_exact_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_779b6c700016.
From Coq Require Ascii.

From Coq Require Import String.

From Coq.Program Require Import Wf.

From Coq Require Import BinPos.

From Coq Require Import ZArith.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Programming.Injection.

Require Import ExtLib.Programming.Show.

Require Import ExtLib.Data.Char.

Require Import ExtLib.Data.String.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Core.RelDec.

Import ShowNotation.

Import Ascii.

Import String.

Import ShowNotation.

From Coq Require Import List.

From Coq Require Import Arith.

From Coq Require Import Lia.

Import ListNotations.

Local Open Scope string_scope.

Lemma string_append_assoc :
  forall a b c : string, a ++ (b ++ c) = (a ++ b) ++ c.
Proof.
  induction a; simpl; intros; [reflexivity | now rewrite IHa].
Qed.

Definition injection_ascii_string : Injection ascii string :=
  fun c => String c EmptyString.

Definition monoid_string : Monoid string :=
  {| monoid_plus := String.append ; monoid_unit := EmptyString |}.

Definition showScheme_string : ShowScheme string :=
  {| show_mon := monoid_string ; show_inj := injection_ascii_string |}.

Definition render_string (m : showM) : string :=
  @runShow string showScheme_string m.

Definition newline : ascii := Ascii.ascii_of_nat 10.

Fixpoint render_list (ss : list showM) : string :=
  match ss with
  | [] => ""
  | s :: ss' => render_string s ++ render_list ss'
  end.

Fixpoint concat_strings (ss : list string) : string :=
  match ss with
  | [] => ""
  | s :: ss' => s ++ concat_strings ss'
  end.

Fixpoint indent_string_spec (ind s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String a s' =>
    if eq_dec a newline
    then String a (ind ++ indent_string_spec ind s')
    else String a (indent_string_spec ind s')
  end.

Definition indent_injection (ind : string) : Injection ascii string :=
  fun a =>
    if eq_dec a newline
    then String a ind
    else String a EmptyString.

Program Fixpoint nat_string_spec (n : nat) {measure n} : string :=
  if Compare_dec.le_gt_dec n 9
  then String (Char.digit2ascii n) EmptyString
  else
    let n' := Nat.div n 10 in
    nat_string_spec n' ++ String (Char.digit2ascii (n - 10 * n')) EmptyString.

Next Obligation.
  (* Termination: in the else-branch we recurse on (n / 10), and we need (n/10 < n). *)
  apply (Nat.div_lt n 10); lia.
Qed.

Lemma render_string_empty :
  render_string empty = EmptyString.
Proof.
  reflexivity.
Qed.

Lemma render_string_inject (c : ascii) :
  render_string (inject c) = String c EmptyString.
Proof.
  reflexivity.
Qed.

Lemma render_string_cat (a b : showM) :
  render_string (cat a b) = render_string a ++ render_string b.
Proof.
  reflexivity.
Qed.

Lemma render_string_show_exact (s : string) :
  render_string (show_exact s) = s.
Proof.
  induction s as [|a s IH]; simpl.
  - apply render_string_empty.
  - rewrite render_string_cat.
    rewrite render_string_inject.
    rewrite IH.
    reflexivity.
Qed.

Lemma concat_strings_app (xs ys : list string) :
  concat_strings (xs ++ ys) = concat_strings xs ++ concat_strings ys.
Proof.
  induction xs as [|x xs IH]; simpl.
  - reflexivity.
  - rewrite IH.
    apply string_append_assoc.
Qed.

Lemma render_string_iter_show_exact (ss : list string) :
  render_string (iter_show (map show_exact ss)) = concat_strings ss.
Proof.
  induction ss as [|s ss IH]; simpl.
  - apply render_string_empty.
  - rewrite render_string_cat.
    rewrite render_string_show_exact.
    rewrite IH.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma render_string_iter_show_exact_app (xs ys : list string) :
  render_string (iter_show (map show_exact (xs ++ ys))) =
  concat_strings xs ++ concat_strings ys.
Proof.
  rewrite render_string_iter_show_exact.
  apply concat_strings_app.
Qed.

End CoqLoad_779b6c700016.
