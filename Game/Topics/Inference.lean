import Game.Doc.Inference

namespace TextII

/-- Bool による含意の計算。 -/
def implicationBool (p q : Bool) : Bool := !p || q

/-- 含意の真理値表を条件分岐として表す。 -/
def implicationTable (p q : Bool) : Bool := if p then q else true

/-- 第2回第6問の排中律。第5回第17問の決定可能性を仮定した証明と比較する。 -/
theorem excludedMiddle (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

/-- 第5回第1問。パースの法則を、P についての排中律を使って示す。 -/
theorem peirce (P Q : Prop) : ((P → Q) → P) → P := by
  intro h
  by_cases hp : P
  exact hp
  apply h
  intro hpos
  exfalso
  exact hp hpos

/-- 二重否定の除去と導入。公理への依存関係を確認するための定理。 -/
theorem doubleNeg (P : Prop) : (¬ ¬ P) ↔ P := by
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp

/-- 前件肯定：後ろ向き推論。公理への依存関係を確認するための定理。 -/
theorem modusPonens (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq
  exact hp

/-- 後件否定：対偶による推論。公理への依存関係を確認するための定理。 -/
theorem modusTollens (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  intro hp
  apply hnq
  apply hpq
  exact hp

/-- 決定可能性が与えられた命題の排中律。公理への依存関係を確認するための定理。 -/
theorem decidableExcludedMiddle (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

end TextII

/-- `TextII.implicationBool p q = (!p || q)`

`TextII.implicationBool p q` が `false` になるのは、前件 p が `true` で後件 q が `false` のときだけです。`unfold TextII.implicationBool` で否定と論理和の計算に戻せます。 -/
DefinitionDoc TextII.implicationBool as "Bool の含意（TextII.implicationBool）"
/-- `TextII.implicationTable p q = (if p then q else true)`

`TextII.implicationTable p q` を `cases p` で調べると、前件が `true` なら後件 q、`false` なら `true` が返ります。 -/
DefinitionDoc TextII.implicationTable as "含意の真理値表（TextII.implicationTable）"
