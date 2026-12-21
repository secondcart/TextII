import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 5
Title "有限性から番号付けを得る"

Introduction "
型 α が有限だと分かっているとき、どの `Fin n` で番号を振れるでしょうか。`letI` でこの証明の間だけ列挙データを登録できます。`α ≃ β` は順逆両方の写像を備えた対応の型で、`Nonempty (α ≃ β)` はそのような対応が存在するという命題です。
"

/-- 有限性から番号付けを得る。 -/
Statement {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  Hint (strict := true) "有限性から `Fintype` を作り局所インスタンスとして登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {α} := Fintype.ofFinite {α}`"
  letI : Fintype α := Fintype.ofFinite α
  Hint "番号の個数には、用意した列挙データからどんな数を取れますか。"
  Hint (hidden := true) "入力例　`refine ⟨Fintype.card {α}, ?_⟩`"
  refine ⟨Fintype.card α, ?_⟩
  Hint "既存の全単射を `Nonempty` の証人として与えます。"
  Hint (hidden := true) "入力例　`exact ⟨Fintype.equivFin {α}⟩`"
  exact ⟨Fintype.equivFin α⟩

NewTactic «letI»
NewDefinition Fintype.ofFinite Fintype.equivFin

Conclusion "
### 証明を振り返る
有限であることから、重複も欠番もない番号付けの存在が分かります。この解答では `Fintype.ofFinite` で列挙データを取り出し、`Fintype.equivFin` で番号付けを一つ選びました。どちらも古典的選択を使う非計算的な構成です。
"
