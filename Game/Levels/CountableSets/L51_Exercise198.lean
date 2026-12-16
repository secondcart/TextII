import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 51
Title "可算無限性"

Introduction "
番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

ここで示すのは `TextII.CountablyInfinite (ℕ × Fin 3)` です。
"

/-- 可算無限性。 -/
Statement : TextII.CountablyInfinite (ℕ × Fin 3) := by
  Hint (strict := true) "単射性と全射性をまとめ、逆向きの全単射を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩`"
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

NewTheorem TextII.block3Surj

Conclusion "
### 紙の証明
組 (a,r) を 3a+r に送ると、商と余りの一意性から単射となり、除法によりすべての自然数が現れる。この全単射の逆が自然数から組全体への列挙を与える。
"
