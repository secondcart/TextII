import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 14
Title "分割の準備：交わるブロックは一致する"

Introduction "
二つのブロック S と T が交わるとき、それらが一致すると示せば、異なるブロックには共通の元がないことが分かります。第10問で使った「共通の元」を、今回はどこから得られますか。
"

/-- 分割の準備：交わるブロックは一致する。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  Hint "{S} の代表元 a と等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hS} with ⟨a, ha⟩`"
  rcases hS with ⟨a, ha⟩
  Hint "{S} を {a} の同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "{T} の代表元 b と等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hT} with ⟨b, hb⟩`"
  rcases hT with ⟨b, hb⟩
  Hint "{T} を {b} の同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {T}`"
  subst T
  Hint "共通の元 {x} を使い、共通の元をもつ同値類の一致を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.classEqOfCommon {h} {a} {b} ⟨{x}, {hxS}, {hxT}⟩`"
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩

Conclusion "
### 紙の証明
S, T をそれぞれ a, b の同値類と書きます。仮定から x が両方の類に属するので、共通の元をもつ同値類の一致を適用すれば S = T を得ます。
"
