import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 19
Title "置換公理図式：恒等対応の値全体"

Introduction "置換は入力ごとに一意な出力を集める原理です。異なる入力が同じ出力を取っても構いません。恒等対応は置換の仮定の使い方を学ぶための例です。"

/-- 置換公理図式：恒等対応の値全体。 -/
Statement {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  Hint "各入力の値が一意に存在することを準備します。"
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  Hint "置換の仮定から値全体 B を得ます。"
  rcases hRep A h with ⟨B, hB⟩
  Hint "B を証人とします。"
  refine ⟨B, ?_⟩
  Hint "任意の対象 y を取ります。"
  intro y
  Hint "所属の同値を二方向で示します。"
  constructor
  Hint "B に属すると仮定します。"
  intro hy
  Hint "A に属する入力 x と対応条件を取り出します。"
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  Hint "y を x に書き換えます。"
  rw [hyx]
  Hint "x の A への所属を使います。"
  exact hx
  Hint "逆方向では A に属すると仮定します。"
  intro hy
  Hint "入力 y 自身を証人として B への所属を得ます。"
  exact (hB y).mpr ⟨y, hy, rfl⟩

NewDefinition TextII.ReplacementFor
NewTheorem TextII.identityUniqueOn

Conclusion "置換公理図式：恒等対応の値全体を証明できました。"
