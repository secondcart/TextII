import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 22
Title "全射性の準備：g(b) が中側なら一つ戻れる"

Introduction "g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。"

/-- 全射性の準備：g(b) が中側なら一つ戻れる。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint "所属する段階を取り出します。"
  Hint (hidden := true) "入力例：`rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  Hint "0 と後続の場合に分けます。帰納法ではありません。"
  Hint (hidden := true) "入力例：`cases n`。変数名は画面に合わせてください。"
  cases n
  Hint "0 の場合は g の像に属さないという仮定になります。"
  Hint (hidden := true) "入力例：`change g b ∉ Set.range g at hn`。変数名は画面に合わせてください。"
  change g b ∉ Set.range g at hn
  Hint "g b は b を証人として像に属するので矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hn ⟨b, rfl⟩)`。変数名は画面に合わせてください。"
  exact False.elim (hn ⟨b, rfl⟩)
  Hint "後続の場合には前問の定理を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sbStepBackSucc f g hg b _ hn`。変数名は画面に合わせてください。"
  exact TextII.sbStepBackSucc f g hg b _ hn

NewTheorem TextII.sbStepBackSucc

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 所属する段階を取り出します。 Lean：`rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩`\n2. 現在のゴールに対応する証明操作を行う。 0 と後続の場合に分けます。帰納法ではありません。 Lean：`cases n`\n3. 定義上等しい具体的な式に読み替える。 0 の場合は g の像に属さないという仮定になります。 Lean：`change g b ∉ Set.range g at hn`\n4. 得られた証明を現在の結論に適用する。 g b は b を証人として像に属するので矛盾します。 Lean：`exact False.elim (hn ⟨b, rfl⟩)`\n5. 得られた証明を現在の結論に適用する。 後続の場合には前問の定理を利用します。 Lean：`exact TextII.sbStepBackSucc f g hg b _ hn`"
