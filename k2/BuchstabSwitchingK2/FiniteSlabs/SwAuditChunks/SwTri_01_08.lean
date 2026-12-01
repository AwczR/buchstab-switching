import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_48 : (checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 48).take 1) ((missIds_01.drop 48).take 1) && checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 48).take 1)) = true := by decide +kernel
theorem swCC_01_48 : ∀ c ∈ ((chunk01.certs.drop 48).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).1
theorem swF1R_01_48 : ∀ c ∈ ((chunk01.certs.drop 48).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).2

private theorem t_49 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 49).take 1) ((missIds_01.drop 49).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 49).take 1)) = true := by decide +kernel
theorem swCC_01_49 : ∀ c ∈ ((chunk01.certs.drop 49).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).1
theorem swF1R_01_49 : ∀ c ∈ ((chunk01.certs.drop 49).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).2

private theorem t_50 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 50).take 1) ((missIds_01.drop 50).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 50).take 1)) = true := by decide +kernel
theorem swCC_01_50 : ∀ c ∈ ((chunk01.certs.drop 50).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).1
theorem swF1R_01_50 : ∀ c ∈ ((chunk01.certs.drop 50).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).2

private theorem t_51 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 51).take 1) ((missIds_01.drop 51).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 51).take 1)) = true := by decide +kernel
theorem swCC_01_51 : ∀ c ∈ ((chunk01.certs.drop 51).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).1
theorem swF1R_01_51 : ∀ c ∈ ((chunk01.certs.drop 51).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).2

private theorem t_52 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 52).take 1) ((missIds_01.drop 52).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 52).take 1)) = true := by decide +kernel
theorem swCC_01_52 : ∀ c ∈ ((chunk01.certs.drop 52).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).1
theorem swF1R_01_52 : ∀ c ∈ ((chunk01.certs.drop 52).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).2

private theorem t_53 : (checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 53).take 1) ((missIds_01.drop 53).take 1) && checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 53).take 1)) = true := by decide +kernel
theorem swCC_01_53 : ∀ c ∈ ((chunk01.certs.drop 53).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).1
theorem swF1R_01_53 : ∀ c ∈ ((chunk01.certs.drop 53).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
