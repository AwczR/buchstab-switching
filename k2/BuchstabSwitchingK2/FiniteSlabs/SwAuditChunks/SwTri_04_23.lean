import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_138 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 138).take 1) ((missIds_04.drop 138).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 138).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 138).take 1)) = true := by decide +kernel
theorem swCC_04_138 : ∀ c ∈ ((chunk04.certs.drop 138).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_138).1).1
theorem swF1_04_138 : ∀ c ∈ ((chunk04.certs.drop 138).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_138).1).2
theorem swF1R_04_138 : ∀ c ∈ ((chunk04.certs.drop 138).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_138).2

private theorem t_139 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 139).take 1) ((missIds_04.drop 139).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 139).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 139).take 1)) = true := by decide +kernel
theorem swCC_04_139 : ∀ c ∈ ((chunk04.certs.drop 139).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_139).1).1
theorem swF1_04_139 : ∀ c ∈ ((chunk04.certs.drop 139).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_139).1).2
theorem swF1R_04_139 : ∀ c ∈ ((chunk04.certs.drop 139).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_139).2

private theorem t_140 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 140).take 1) ((missIds_04.drop 140).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 140).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 140).take 1)) = true := by decide +kernel
theorem swCC_04_140 : ∀ c ∈ ((chunk04.certs.drop 140).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_140).1).1
theorem swF1_04_140 : ∀ c ∈ ((chunk04.certs.drop 140).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_140).1).2
theorem swF1R_04_140 : ∀ c ∈ ((chunk04.certs.drop 140).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_140).2

private theorem t_141 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 141).take 1) ((missIds_04.drop 141).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 141).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 141).take 1)) = true := by decide +kernel
theorem swCC_04_141 : ∀ c ∈ ((chunk04.certs.drop 141).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_141).1).1
theorem swF1_04_141 : ∀ c ∈ ((chunk04.certs.drop 141).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_141).1).2
theorem swF1R_04_141 : ∀ c ∈ ((chunk04.certs.drop 141).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_141).2

private theorem t_142 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 142).take 1) ((missIds_04.drop 142).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 142).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 142).take 1)) = true := by decide +kernel
theorem swCC_04_142 : ∀ c ∈ ((chunk04.certs.drop 142).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_142).1).1
theorem swF1_04_142 : ∀ c ∈ ((chunk04.certs.drop 142).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_142).1).2
theorem swF1R_04_142 : ∀ c ∈ ((chunk04.certs.drop 142).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_142).2

private theorem t_143 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 143).take 1) ((missIds_04.drop 143).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 143).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 143).take 1)) = true := by decide +kernel
theorem swCC_04_143 : ∀ c ∈ ((chunk04.certs.drop 143).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_143).1).1
theorem swF1_04_143 : ∀ c ∈ ((chunk04.certs.drop 143).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_143).1).2
theorem swF1R_04_143 : ∀ c ∈ ((chunk04.certs.drop 143).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_143).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
