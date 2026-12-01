import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_138 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 138).take 1) ((missIds_05.drop 138).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 138).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 138).take 1)) = true := by decide +kernel
theorem swCC_05_138 : ∀ c ∈ ((chunk05.certs.drop 138).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_138).1).1
theorem swF1_05_138 : ∀ c ∈ ((chunk05.certs.drop 138).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_138).1).2
theorem swF1R_05_138 : ∀ c ∈ ((chunk05.certs.drop 138).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_138).2

private theorem t_139 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 139).take 1) ((missIds_05.drop 139).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 139).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 139).take 1)) = true := by decide +kernel
theorem swCC_05_139 : ∀ c ∈ ((chunk05.certs.drop 139).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_139).1).1
theorem swF1_05_139 : ∀ c ∈ ((chunk05.certs.drop 139).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_139).1).2
theorem swF1R_05_139 : ∀ c ∈ ((chunk05.certs.drop 139).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_139).2

private theorem t_140 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 140).take 1) ((missIds_05.drop 140).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 140).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 140).take 1)) = true := by decide +kernel
theorem swCC_05_140 : ∀ c ∈ ((chunk05.certs.drop 140).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_140).1).1
theorem swF1_05_140 : ∀ c ∈ ((chunk05.certs.drop 140).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_140).1).2
theorem swF1R_05_140 : ∀ c ∈ ((chunk05.certs.drop 140).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_140).2

private theorem t_141 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 141).take 1) ((missIds_05.drop 141).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 141).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 141).take 1)) = true := by decide +kernel
theorem swCC_05_141 : ∀ c ∈ ((chunk05.certs.drop 141).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_141).1).1
theorem swF1_05_141 : ∀ c ∈ ((chunk05.certs.drop 141).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_141).1).2
theorem swF1R_05_141 : ∀ c ∈ ((chunk05.certs.drop 141).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_141).2

private theorem t_142 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 142).take 1) ((missIds_05.drop 142).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 142).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 142).take 1)) = true := by decide +kernel
theorem swCC_05_142 : ∀ c ∈ ((chunk05.certs.drop 142).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_142).1).1
theorem swF1_05_142 : ∀ c ∈ ((chunk05.certs.drop 142).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_142).1).2
theorem swF1R_05_142 : ∀ c ∈ ((chunk05.certs.drop 142).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_142).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
