import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 28
Title "自然数の例：Aₙ₊₁ の形"

Introduction "Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。"

/-- 自然数の例：Aₙ₊₁ の形。 -/
Statement (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の a について所属を比較します。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "像の所属条件と一点集合の所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)`。変数名は画面に合わせてください。"
  change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)
  Hint "帰納法の仮定を使います。"
  Hint (hidden := true) "入力例：`rw [ih]`。変数名は画面に合わせてください。"
  rw [ih]
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左辺の存在命題を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "証人と所属、等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, hx, heq⟩
  Hint (strict := true) "一点集合への所属を等号に変換します。"
  Hint (hidden := true) "入力例：`have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx`。変数名は画面に合わせてください。"
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  Hint "二回後続を取った値を計算します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "逆方向では a の値の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro ha`。変数名は画面に合わせてください。"
  intro ha
  Hint "2n を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨2 * n, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨2 * n, ?_, ?_⟩
  Hint "証人が一点集合に属することを示します。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr rfl`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "合成後の値の等号を示します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.succStageZero

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の a について所属を比較します。 Lean：`intro a`\n3. 定義上等しい具体的な式に読み替える。 像の所属条件と一点集合の所属条件を展開します。 Lean：`change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)`\n4. 等式または同値を用いて書き換える。 帰納法の仮定を使います。 Lean：`rw [ih]`\n5. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 左辺の存在命題を仮定します。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 証人と所属、等号を取り出します。 Lean：`rcases h with ⟨x, hx, heq⟩`\n8. 後で利用する中間結果を証明する。 一点集合への所属を等号に変換します。 Lean：`have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx`\n9. 整数・自然数の線形算術を確認する。 二回後続を取った値を計算します。 Lean：`omega`\n10. 仮定を置くか、任意の対象を固定する。 逆方向では a の値の等号を仮定します。 Lean：`intro ha`\n11. 現在のゴールに対応する証明操作を行う。 2n を証人に選びます。 Lean：`refine ⟨2 * n, ?_, ?_⟩`\n12. 得られた証明を現在の結論に適用する。 証人が一点集合に属することを示します。 Lean：`exact Set.mem_singleton_iff.mpr rfl`\n13. 整数・自然数の線形算術を確認する。 合成後の値の等号を示します。 Lean：`omega`"
