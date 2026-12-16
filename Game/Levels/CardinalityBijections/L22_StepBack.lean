import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 22
Title "全射性の準備：g(b) が中側なら一つ戻れる"

Introduction "
g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。
"

/-- 全射性の準備：g(b) が中側なら一つ戻れる。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint (strict := true) "所属する段階を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.sbStarMem {f} {g} ({g} {b})).mp {hb} with ⟨n, hn⟩`"
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  Hint (strict := true) "0 と後続の場合に分けます。帰納法ではありません。"
  Hint (hidden := true) (strict := true) "入力例　`cases {n}`"
  cases n
  Hint (strict := true) "{g} {b} は {b} を証人として像に属するので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hn} ⟨{b}, rfl⟩)`"
  exact False.elim (hn ⟨b, rfl⟩)
  Hint (strict := true) "後続の場合には前問の定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbStepBackSucc {f} {g} {hg} {b} _ {hn}`"
  exact TextII.sbStepBackSucc f g hg b _ hn

NewTheorem TextII.sbStepBackSucc

Conclusion "
### 証明を振り返る
g b は g の像にあるので、最初の段階には入れません。A* に属するなら後続段階に現れ、そこから一段前の元に戻れます。
"
