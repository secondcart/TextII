import Game.Topics.Maps

World "Maps"
Level 4
Title "グラフでは出力がただ一つ存在する"

Introduction "一意存在 ∃! は証人・条件の成立・証人の一意性を要求します。異なる入力の出力を比較する命題ではありません。"

/-- グラフでは出力がただ一つ存在する。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  Hint "出力の証人として f a を選び、存在性と一意性を残します。"
  refine ⟨f a, ?_, ?_⟩
  Hint "グラフの所属条件を等号に直します。"
  change f a = f a
  Hint "同じ値の等号です。"
  rfl
  Hint "別の候補 b と所属の証明を取ります。"
  intro b hb
  Hint "所属の仮定を等号に変えます。"
  change f a = b at hb
  Hint "等号の向きを逆にします。"
  exact hb.symm

Conclusion "任意の入力 a に対応する出力は f a だけです。"
