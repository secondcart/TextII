import Game.Levels.EquivalenceRelations.L01_EvenDiffEquiv
import Game.Levels.EquivalenceRelations.L02_ModRelIntro
import Game.Levels.EquivalenceRelations.L03_ModRelNot
import Game.Levels.EquivalenceRelations.L04_ModRefl
import Game.Levels.EquivalenceRelations.L05_ModSymm
import Game.Levels.EquivalenceRelations.L06_ModTrans
import Game.Levels.EquivalenceRelations.L07_ModEquiv
import Game.Levels.EquivalenceRelations.L08_ClassMembership
import Game.Levels.EquivalenceRelations.L09_ClassRefl
import Game.Levels.EquivalenceRelations.L10_CommonClass
import Game.Levels.EquivalenceRelations.L11_ClassEqIff
import Game.Levels.EquivalenceRelations.L12_ClassThree
import Game.Levels.EquivalenceRelations.L13_ClassNonempty
import Game.Levels.EquivalenceRelations.L14_ClassOverlap
import Game.Levels.EquivalenceRelations.L15_ClassCover
import Game.Levels.EquivalenceRelations.L16_ClassesPartition
import Game.Levels.EquivalenceRelations.L17_SameBlockRefl
import Game.Levels.EquivalenceRelations.L18_SameBlockSymm
import Game.Levels.EquivalenceRelations.L19_SameBlockTrans
import Game.Levels.EquivalenceRelations.L20_PartitionEquiv
import Game.Levels.EquivalenceRelations.L21_RelationRoundTrip
import Game.Levels.EquivalenceRelations.L22_BlockClass
import Game.Levels.EquivalenceRelations.L23_PartitionRoundTrip
import Game.Levels.EquivalenceRelations.L24_QuotientSound
import Game.Levels.EquivalenceRelations.L25_QuotientExact
import Game.Levels.EquivalenceRelations.L26_Class4Description
import Game.Levels.EquivalenceRelations.L27_Mod4Remainder
import Game.Levels.EquivalenceRelations.L28_RemainderCases
import Game.Levels.EquivalenceRelations.L29_Mod4Four
import Game.Levels.EquivalenceRelations.L30_Mod4Distinct
import Game.Levels.EquivalenceRelations.L31_Mod4Classes
import Game.Levels.EquivalenceRelations.L32_BlockRelIff
import Game.Levels.EquivalenceRelations.L33_BlockPairs

World "EquivalenceRelations"
Title "第11回　同値関係と商集合"
Introduction "
整数の 1 と 4 は別の数ですが、3 で割った余りは同じです。どんなときに二つの元を同じものとみなせるでしょうか。

前半では同値関係と同値類を学びます。中盤では、同じものとみなす規則と、元を重なりなく分ける方法が互いに復元できることを示します。後半では Lean の商型を使い、法 4 の同値類と、二つのブロックが定める順序対を列挙します。
"
Conclusion "
### 関係と分割の二つの往復

反射性・対称性・推移性を備えた関係が同値関係です。ある元と同値な元を集めた集合を同値類といい、同値類全体は元の型を重なりなく覆う分割になります。逆に、分割があれば「同じブロックに入る」という同値関係を作れます。

- 第21問では、関係から分割を作り、もう一度関係に戻しました。どの二つの元についても、同じ類に入ることと元の関係が成り立つことは同値です。
- 第23問では、分割から関係を作り、同値類を集め直しました。各ブロックはその中の元を代表元とする同値類に一致するので、元の分割が戻ります。

### 代表元を取り替える

第12問では法 3 の同値類の代表元を 3 から 0 に、第29問では法 4 の同値類の代表元を整数 n から余り `n % 4` に替えました。同値類全体の集合が商集合です。Lean の商型 `Quotient` では一つの類を一つの元として扱い、代表元が同値なとき、ちょうど `⟦a⟧ = ⟦b⟧` が成り立ちます。

### 証明を振り返る

この回では排中律による場合分けを使わず、定義や仮定から関係と所属を取り出して証明しました。第29問の四つの場合は、第28問で示した余りについての選言を分けたものです。

第14回「単射・全射・全単射」も終えたら、第16回「写像の合成と商集合」で、代表元を取り替えても写像の値が変わらないための条件を調べましょう。
"
