import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_6 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 6).take 1) ((missIds_01.drop 6).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 6).take 1)) = true := by decide +kernel
theorem swCC_01_6 : ∀ c ∈ ((chunk01.certs.drop 6).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_6).1
theorem swF1R_01_6 : ∀ c ∈ ((chunk01.certs.drop 6).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_6).2

private theorem t_7 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 7).take 1) ((missIds_01.drop 7).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 7).take 1)) = true := by decide +kernel
theorem swCC_01_7 : ∀ c ∈ ((chunk01.certs.drop 7).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_7).1
theorem swF1R_01_7 : ∀ c ∈ ((chunk01.certs.drop 7).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_7).2

private theorem t_8 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 8).take 1) ((missIds_01.drop 8).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 8).take 1)) = true := by decide +kernel
theorem swCC_01_8 : ∀ c ∈ ((chunk01.certs.drop 8).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_8).1
theorem swF1R_01_8 : ∀ c ∈ ((chunk01.certs.drop 8).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_8).2

private theorem t_9 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 9).take 1) ((missIds_01.drop 9).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 9).take 1)) = true := by decide +kernel
theorem swCC_01_9 : ∀ c ∈ ((chunk01.certs.drop 9).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_9).1
theorem swF1R_01_9 : ∀ c ∈ ((chunk01.certs.drop 9).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_9).2

private theorem t_10 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 10).take 1) ((missIds_01.drop 10).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 10).take 1)) = true := by decide +kernel
theorem swCC_01_10 : ∀ c ∈ ((chunk01.certs.drop 10).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_10).1
theorem swF1R_01_10 : ∀ c ∈ ((chunk01.certs.drop 10).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_10).2

private theorem t_11 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 11).take 1) ((missIds_01.drop 11).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 11).take 1)) = true := by decide +kernel
theorem swCC_01_11 : ∀ c ∈ ((chunk01.certs.drop 11).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_11).1
theorem swF1R_01_11 : ∀ c ∈ ((chunk01.certs.drop 11).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_11).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
