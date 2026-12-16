import Game.Topics.Maps

World "Maps"
Level 4
Title "グラフでは出力がただ一つ存在する"

Introduction "一意存在 ∃! は証人・条件の成立・証人の一意性を要求します。異なる入力の出力を比較する命題ではありません。"

/-- グラフでは出力がただ一つ存在する。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  Hint "出力の証人として f a を選び、存在性と一意性を残します。"
  Hint (hidden := true) "入力例：`refine ⟨f a, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨f a, ?_, ?_⟩
  Hint "グラフの所属条件を等号に直します。"
  Hint (hidden := true) "入力例：`change f a = f a`。変数名は画面に合わせてください。"
  change f a = f a
  Hint "同じ値の等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "別の候補 b と所属の証明を取ります。"
  Hint (hidden := true) "入力例：`intro b hb`。変数名は画面に合わせてください。"
  intro b hb
  Hint "所属の仮定を等号に変えます。"
  Hint (hidden := true) "入力例：`change f a = b at hb`。変数名は画面に合わせてください。"
  change f a = b at hb
  Hint "等号の向きを逆にします。"
  Hint (hidden := true) "入力例：`exact hb.symm`。変数名は画面に合わせてください。"
  exact hb.symm

Conclusion "任意の入力 a に対応する出力は f a だけです。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 出力の証人として f a を選び、存在性と一意性を残します。 Lean：`refine ⟨f a, ?_, ?_⟩`\n2. 定義上等しい具体的な式に読み替える。 グラフの所属条件を等号に直します。 Lean：`change f a = f a`\n3. 両辺が定義上等しいことを確認する。 同じ値の等号です。 Lean：`rfl`\n4. 仮定を置くか、任意の対象を固定する。 別の候補 b と所属の証明を取ります。 Lean：`intro b hb`\n5. 定義上等しい具体的な式に読み替える。 所属の仮定を等号に変えます。 Lean：`change f a = b at hb`\n6. 得られた証明を現在の結論に適用する。 等号の向きを逆にします。 Lean：`exact hb.symm`"
