import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 12
Title "演習26.3(2)-A：第一代表元の取り替え"

Introduction "積を含む等式では分配法則による整理と、同値関係の書き換えを分けます。"

/-- 演習26.3(2)-A：第一代表元の取り替え。 -/
Statement (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  Hint "仮定を交差和にします。"
  Hint (hidden := true) "入力例：`change p.1 + p'.2 = p.2 + p'.1 at h`。変数名は画面に合わせてください。"
  change p.1 + p'.2 = p.2 + p'.1 at h
  Hint "積の同値性を展開します。"
  Hint (hidden := true) "入力例：`change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)`。変数名は画面に合わせてください。"
  change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)
  Hint (strict := true) "左辺を交差和の積として整理します。"
  Hint (hidden := true) "入力例：`have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring`。変数名は画面に合わせてください。"
  have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring
  Hint (strict := true) "右辺も同じ形に整理します。"
  Hint (hidden := true) "入力例：`have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring`。変数名は画面に合わせてください。"
  have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring
  Hint "両辺を整理した形に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hl, hr, h]`。変数名は画面に合わせてください。"
  rw [hl, hr, h]

NewDefinition TextII.intMulPair
NewTheorem TextII.intAddFive

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定を交差和にします。 Lean：`change p.1 + p'.2 = p.2 + p'.1 at h`\n2. 定義上等しい具体的な式に読み替える。 積の同値性を展開します。 Lean：`change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)`\n3. 後で利用する中間結果を証明する。 左辺を交差和の積として整理します。 Lean：`have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring`\n4. 後で利用する中間結果を証明する。 右辺も同じ形に整理します。 Lean：`have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring`\n5. 等式または同値を用いて書き換える。 両辺を整理した形に書き換えます。 Lean：`rw [hl, hr, h]`"
