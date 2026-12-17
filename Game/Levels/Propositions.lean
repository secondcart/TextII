import Game.Levels.Propositions.L01_TrueArithmetic
import Game.Levels.Propositions.L02_FalseEven
import Game.Levels.Propositions.L03_PropAndBool
import Game.Levels.Propositions.L04_PrimeCounterexample
import Game.Levels.Propositions.L05_PredicateAtValue
import Game.Levels.Propositions.L06_DifferentInputs
import Game.Levels.Propositions.L07_FixedVariable
import Game.Levels.Propositions.L08_UniversalPredicate
import Game.Levels.Propositions.L09_FreeAndBound
import Game.Levels.Propositions.L10_RenameBound
import Game.Levels.Propositions.L11_VariableCapture
import Game.Levels.Propositions.L12_PropositionalVariables
import Game.Levels.Propositions.L13_PredicateVariables
import Game.Levels.Propositions.L14_PrimeEleven
import Game.Levels.Propositions.L15_PositiveSquarePlusOne
import Game.Levels.Propositions.L16_RationalWitness

World "Propositions"
Title "第1回　命題と真理値"
Introduction "
### 第1回：命題と真理値
前作では命題をどう証明するか学びました。今回は命題そのものの意味を考えます。命題関数、自由変数、束縛変数を区別して読み、Leanで表します。

- 第1〜4問：命題・真偽・`Prop` と `Bool`・反例
- 第5〜8問：命題関数と代入、変数の固定、全称量化
- 第9〜11問：自由変数・束縛変数・変数名の変更
- 第12〜13問：命題変数と命題関数の違い
- 第14〜16問：確認演習

すべての命題について計算で真偽が決まるわけではありません。また、証明の対象である式は、宣言された変数を含んでも `Prop` になり得ます。値や意味が不明な自然言語の文をそのまま証明することはできません。

問題ごとに、ゴールと仮定を読み、証明方針を考え、Typewriterで一手ずつ入力してください。

第3・14・15・16問には、クリア後に紙で考える課題があります。解答はゲームに入力せず、まず自分の言葉で書いてみましょう。[第1回の解説](https://github.com/secondcart/TextII/blob/main/docs/world01.md) で各問の「紙の課題の解答例を開く」を押すと、答えを確かめられます。
"
Conclusion "
式の型が `Prop` なのか `Bool` なのか、どの変数がまだ自由なのかを確認しましょう。

次に学べるのは第2回「否定・連言・選言」です。
"
