(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: digit2ascii_lt10
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa383329a9d3.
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


(* Extracted target lemma. *)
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

End CoqLoad_fa383329a9d3.
