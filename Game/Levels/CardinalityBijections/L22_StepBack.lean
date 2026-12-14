import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 22
Title "全射性の準備：g(b) が中側なら一つ戻れる"

Introduction "g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。"

/-- 全射性の準備：g(b) が中側なら一つ戻れる。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint "所属する段階を取り出します。"
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  Hint "0 と後続の場合に分けます。帰納法ではありません。"
  cases n
  Hint "0 の場合は g の像に属さないという仮定になります。"
  change g b ∉ Set.range g at hn
  Hint "g b は b を証人として像に属するので矛盾します。"
  exact False.elim (hn ⟨b, rfl⟩)
  Hint "後続の場合には前問の定理を利用します。"
  exact TextII.sbStepBackSucc f g hg b _ hn

NewTheorem TextII.sbStepBackSucc

Conclusion "ここで証明した内容を次の問題でも利用します。"
