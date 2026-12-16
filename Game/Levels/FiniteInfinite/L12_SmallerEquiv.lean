import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 12
Title "帰納法の準備：一つ小さい全単射"

Introduction "
三つの全単射を合成します。e.trans d は e を適用してから d を適用する合成です。Fin.last m と e (Fin.last m) を取り除きます。
"

/-- 帰納法の準備：一つ小さい全単射。 -/
Statement (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  Hint (strict := true) "一つ小さい全単射を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.smallerFinEquiv {m} {n} {e}⟩`"
  exact ⟨TextII.smallerFinEquiv m n e⟩

NewDefinition TextII.smallerFinEquiv

Conclusion "
### 証明を振り返る
対応する一組を除いて両側の番号を詰め直すと、元の全単射から両方の個数を一つ減らした全単射が得られます。ここで帰納仮定が使えます。
"
