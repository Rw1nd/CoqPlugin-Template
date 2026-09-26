(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: digit2ascii_lt10_bounds
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a319ecfd7a0.
Require Import Coq.Strings.Ascii.

Require Import ExtLib.Data.Bool.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Core.RelDec.

Export Ascii.

Require Import Coq.micromega.Lia.

Definition digit2ascii (n : nat) : Ascii.ascii :=
  match n with
  | 0 => "0"
  | 1 => "1"
  | 2 => "2"
  | 3 => "3"
  | 4 => "4"
  | 5 => "5"
  | 6 => "6"
  | 7 => "7"
  | 8 => "8"
  | 9 => "9"
  | n => ascii_of_nat (n - 10 + nat_of_ascii "A")
  end%char.

Definition chr_newline : ascii := Eval compute in ascii_of_nat 10.

Lemma nat_of_ascii_0 :
  nat_of_ascii "0"%char = 48.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma nat_of_ascii_9 :
  nat_of_ascii "9"%char = 57.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma digit2ascii_lt10 :
  forall n, n < 10 ->
    digit2ascii n = ascii_of_nat (nat_of_ascii "0"%char + n).
Proof.
  intros n H.
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  lia.
Qed.

Lemma digit2ascii_lt10_code :
  forall n, n < 10 ->
    nat_of_ascii (digit2ascii n) = nat_of_ascii "0"%char + n.
Proof.
  intros n H.
  rewrite digit2ascii_lt10 by exact H.
  apply nat_ascii_embedding.
  rewrite nat_of_ascii_0.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma digit2ascii_lt10_bounds :
  forall n, n < 10 ->
    nat_of_ascii "0"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "9"%char.
Proof.
  intros n H.
  rewrite digit2ascii_lt10_code by exact H.
  rewrite nat_of_ascii_0, nat_of_ascii_9.
  lia.
Qed.

End CoqLoad_8a319ecfd7a0.
