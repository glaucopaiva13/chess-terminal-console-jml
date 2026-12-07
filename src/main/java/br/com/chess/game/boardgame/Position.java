package br.com.chess.game.boardgame;

// CONCLUÍDO

public class Position {
    private /*@ spec_public @*/ int row;
    private /*@ spec_public @*/ int column;

    /*@ public normal_behavior
    @ ensures this.row == row;
    @ ensures this.column == column;
    @*/
    public /*@ pure @*/ Position(int row, int column) {
        this.row = row;
        this.column = column;
    }

    /*@ public normal_behavior
    @ ensures \result == row;
    @*/
    public /*@ pure @*/ int getRow() {
        return row;
    }

    /*@ public normal_behavior
    @ assignable this.row; 
    @ ensures this.row == row; 
    @*/
    public void setRow(int row) {
        this.row = row;
    }

    /*@ public normal_behavior
    @ ensures \result == column;
    @*/
    public /*@ pure @*/int getColumn() {
        return column;
    }

    //@ public normal_behavior
    //@ assignable this.column;
    //@ ensures this.column == column;
    public void setColumn(int column) {
        this.column = column;
    }

    //@ public normal_behavior
    //@ assignable this.row, this.column;
    //@ ensures this.row == row;
    //@ ensures this.column == column;
    public void setValues(int row, int column) {
        this.row = row;
        this.column = column;
    }

    /*
    * Método com skipesc devido a uma limitação conhecida do OpenJML (Issue #1010 no github):
    * Object.toString() impõe public normal_behavior e exige representação de modelString,
    * mas as especificações da JDK no OpenJML não garantem ausência de exceções
    * na concatenação de strings (+) e conversão de inteiros.
    */
    @Override
    public /*@ pure skipesc @*/String toString() {
        return row + ", " + column;
    }
}
