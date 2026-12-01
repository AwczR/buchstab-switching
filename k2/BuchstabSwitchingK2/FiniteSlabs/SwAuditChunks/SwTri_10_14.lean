import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_84 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 84).take 1) ((missIds_10.drop 84).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 84).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 84).take 1)) = true := by decide +kernel
theorem swCC_10_84 : ∀ c ∈ ((chunk10.certs.drop 84).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_84).1).1
theorem swF1_10_84 : ∀ c ∈ ((chunk10.certs.drop 84).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_84).1).2
theorem swF1R_10_84 : ∀ c ∈ ((chunk10.certs.drop 84).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_84).2

private theorem t_85 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 85).take 1) ((missIds_10.drop 85).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 85).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 85).take 1)) = true := by decide +kernel
theorem swCC_10_85 : ∀ c ∈ ((chunk10.certs.drop 85).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_85).1).1
theorem swF1_10_85 : ∀ c ∈ ((chunk10.certs.drop 85).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_85).1).2
theorem swF1R_10_85 : ∀ c ∈ ((chunk10.certs.drop 85).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_85).2

private theorem t_86 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 86).take 1) ((missIds_10.drop 86).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 86).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 86).take 1)) = true := by decide +kernel
theorem swCC_10_86 : ∀ c ∈ ((chunk10.certs.drop 86).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_86).1).1
theorem swF1_10_86 : ∀ c ∈ ((chunk10.certs.drop 86).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_86).1).2
theorem swF1R_10_86 : ∀ c ∈ ((chunk10.certs.drop 86).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_86).2

private theorem t_87 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 87).take 1) ((missIds_10.drop 87).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 87).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 87).take 1)) = true := by decide +kernel
theorem swCC_10_87 : ∀ c ∈ ((chunk10.certs.drop 87).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_87).1).1
theorem swF1_10_87 : ∀ c ∈ ((chunk10.certs.drop 87).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_87).1).2
theorem swF1R_10_87 : ∀ c ∈ ((chunk10.certs.drop 87).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_87).2

private theorem t_88 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 88).take 1) ((missIds_10.drop 88).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 88).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 88).take 1)) = true := by decide +kernel
theorem swCC_10_88 : ∀ c ∈ ((chunk10.certs.drop 88).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_88).1).1
theorem swF1_10_88 : ∀ c ∈ ((chunk10.certs.drop 88).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_88).1).2
theorem swF1R_10_88 : ∀ c ∈ ((chunk10.certs.drop 88).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_88).2

private theorem t_89 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 89).take 1) ((missIds_10.drop 89).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 89).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 89).take 1)) = true := by decide +kernel
theorem swCC_10_89 : ∀ c ∈ ((chunk10.certs.drop 89).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_89).1).1
theorem swF1_10_89 : ∀ c ∈ ((chunk10.certs.drop 89).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_89).1).2
theorem swF1R_10_89 : ∀ c ∈ ((chunk10.certs.drop 89).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_89).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
