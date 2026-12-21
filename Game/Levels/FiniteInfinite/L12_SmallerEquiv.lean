import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 12
Title "帰納法：一つ小さい全単射"

Introduction "
第8問の「一組を除く」操作と、第11問の「番号を振り直す」操作を結び付けましょう。`Fin.last m` を除くと、相手からはどの番号を除きますか。`e.trans d` は e の後に d を使う合成です。
"

/-- 帰納法：一つ小さい全単射。 -/
Statement (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  Hint "一つ小さい全単射を証人にします。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.smallerFinEquiv {m} {n} {e}⟩`"
  exact ⟨TextII.smallerFinEquiv m n e⟩

NewDefinition TextII.smallerFinEquiv

Conclusion "
### 証明を振り返る
対応する一組を除いて両側の番号を詰め直すと、元の全単射から両方の個数を一つ減らした全単射が得られます。ここで帰納仮定が使えます。
"
