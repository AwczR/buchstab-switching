import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_144 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 144).take 1) ((missIds_04.drop 144).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 144).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 144).take 1)) = true := by decide +kernel
theorem swCC_04_144 : ∀ c ∈ ((chunk04.certs.drop 144).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_144).1).1
theorem swF1_04_144 : ∀ c ∈ ((chunk04.certs.drop 144).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_144).1).2
theorem swF1R_04_144 : ∀ c ∈ ((chunk04.certs.drop 144).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_144).2

private theorem t_145 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 145).take 1) ((missIds_04.drop 145).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 145).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 145).take 1)) = true := by decide +kernel
theorem swCC_04_145 : ∀ c ∈ ((chunk04.certs.drop 145).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_145).1).1
theorem swF1_04_145 : ∀ c ∈ ((chunk04.certs.drop 145).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_145).1).2
theorem swF1R_04_145 : ∀ c ∈ ((chunk04.certs.drop 145).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_145).2

private theorem t_146 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 146).take 1) ((missIds_04.drop 146).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 146).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 146).take 1)) = true := by decide +kernel
theorem swCC_04_146 : ∀ c ∈ ((chunk04.certs.drop 146).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_146).1).1
theorem swF1_04_146 : ∀ c ∈ ((chunk04.certs.drop 146).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_146).1).2
theorem swF1R_04_146 : ∀ c ∈ ((chunk04.certs.drop 146).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_146).2

private theorem t_147 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 147).take 1) ((missIds_04.drop 147).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 147).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 147).take 1)) = true := by decide +kernel
theorem swCC_04_147 : ∀ c ∈ ((chunk04.certs.drop 147).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_147).1).1
theorem swF1_04_147 : ∀ c ∈ ((chunk04.certs.drop 147).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_147).1).2
theorem swF1R_04_147 : ∀ c ∈ ((chunk04.certs.drop 147).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_147).2

private theorem t_148 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 148).take 1) ((missIds_04.drop 148).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 148).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 148).take 1)) = true := by decide +kernel
theorem swCC_04_148 : ∀ c ∈ ((chunk04.certs.drop 148).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_148).1).1
theorem swF1_04_148 : ∀ c ∈ ((chunk04.certs.drop 148).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_148).1).2
theorem swF1R_04_148 : ∀ c ∈ ((chunk04.certs.drop 148).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_148).2

private theorem t_149 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 149).take 1) ((missIds_04.drop 149).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 149).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 149).take 1)) = true := by decide +kernel
theorem swCC_04_149 : ∀ c ∈ ((chunk04.certs.drop 149).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_149).1).1
theorem swF1_04_149 : ∀ c ∈ ((chunk04.certs.drop 149).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_149).1).2
theorem swF1R_04_149 : ∀ c ∈ ((chunk04.certs.drop 149).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_149).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
